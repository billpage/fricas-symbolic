#!/usr/bin/env python3
"""Generate docs/tutorial/tutorial.ipynb, a jFriCAS notebook of the tutorial.

    python3 tools/tutorial/build_notebook.py            # write tutorial.ipynb
    python3 tools/tutorial/build_notebook.py --check    # fail if it differs

The notebook is built from the same two sources as tutorial.md: the template
docs/tutorial/tutorial.src.md and the recorded transcripts in
docs/tutorial/transcripts/.  Each <!--run:NAME:SECTION--> placeholder becomes
code cells holding that section's commands; the text between placeholders
becomes markdown cells.  Nothing is typed by hand, so edit the template or
re-record the transcript, never the notebook.

Cells.  A run of commands that set things up (`)clear`, macros, declarations,
function definitions) shares one cell; every other command has a cell of its
own.  The saved
outputs are those of the recorded run, in FriCAS's one-line form, so the
notebook reads on GitHub without being run; running a cell in jFriCAS
replaces them.  Two set-up cells at the top compile the library into
build/notebook/ and choose the output format.

Markdown.  A paragraph after a "<!-- not in notebook -->" line is left out
(the tutorial's link to this notebook).  Math written as $`...`$ for GitHub's markdown renderer becomes
$...$ (notebook renderers use plain MathJax); relative links become absolute
github.com links (a notebook resolves them against a commit, not the file);
each heading gets an <a id> anchor with GitHub's slug, so the tutorial's
"#use-case-..." links work in Jupyter too.

Needs Python 3 only (no nbformat, no FriCAS).
"""
import argparse
import difflib
import json
import posixpath
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parse_run import parse  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
TUT = ROOT / 'docs' / 'tutorial'
REPO = 'billpage/fricas-symbolic'
BRANCH = 'main'
SOURCE_DIR = 'docs/tutorial'

DECL = re.compile(r"^[A-Za-z0-9_]+ : .* := ")
FUNDEF = re.compile(r"^[A-Za-z0-9_]+\(.*\) : .* == ")
PLACEHOLDER = re.compile(r'<!--run:([\w-]+):([\w+-]+)-->')

ABOUT = """\
## About this notebook

This is the tutorial below as a [Jupyter](https://jupyter.org) notebook for the \
[jFriCAS](https://github.com/fricas/jfricas) kernel (FriCAS 1.4.0 or later). \
It is generated from the same sources as \
[`tutorial.md`](https://github.com/billpage/fricas-symbolic/blob/main/docs/tutorial/tutorial.md) \
by [`tools/tutorial/build_notebook.py`](https://github.com/billpage/fricas-symbolic/blob/main/tools/tutorial/build_notebook.py), \
so edit `tutorial.src.md`, not this file.

- **The saved outputs** are copied from the recorded run named in §8, in FriCAS's one-line form. Running a cell replaces them with what your FriCAS prints.
- **Open the notebook from `docs/tutorial/` in a clone of the repository.** The first cell compiles `src/algebra/symexpr.spad` and `symbolic.spad` into `build/notebook/` (about a minute, with a lot of compiler output). If `make check` has been run, `)lib )dir ../../build/symbolic`, given twice, loads the compiled library instead.
- **The second cell chooses the output format.** It must come after the compile, because `)compile` and `)lib` reset it. `Format1D` gives the one-line form of the tutorial, which can be pasted back as input; `FormatMathJax` typesets.
- **Seven errors are intended**, in use cases 7 and 9; the cells after them still run.
"""

SETUP_COMPILE = """\
)version
)system mkdir -p ../../build/notebook
)cd ../../build/notebook
)compile ../../src/algebra/symexpr.spad
)compile ../../src/algebra/symbolic.spad"""

SETUP_FORMAT = """\
)set output algebra off
setFormat!(Format1D)$JFriCASSupport
-- for typeset output instead: setFormat!(FormatMathJax)$JFriCASSupport
)set break resume"""


# ---------------------------------------------------------------- markdown

def gh_slug(heading):
    """GitHub's anchor for a heading: lower case, punctuation dropped,
    spaces to hyphens."""
    s = re.sub(r'`', '', heading.strip().lower())
    s = re.sub(r'[^\w\- ]', '', s)
    return s.replace(' ', '-')


def convert_math(text):
    text = re.sub(r"```math\n(.*?)\n```",
                  lambda m: "$$\n" + m.group(1) + "\n$$", text, flags=re.DOTALL)
    return re.sub(r"\$`([^`]*?)`\$", r"$\1$", text)


def absolute_links(text):
    pat = re.compile(r'\[([^\]]*)\]\(([^)\s]+)\)')

    def repl(m):
        label, target = m.group(1), m.group(2)
        if target.startswith(('http://', 'https://', '#', 'mailto:')):
            return m.group(0)
        resolved = posixpath.normpath(posixpath.join(SOURCE_DIR, target))
        return f'[{label}](https://github.com/{REPO}/blob/{BRANCH}/{resolved})'

    return pat.sub(repl, text)


def anchor_headings(text):
    def repl(m):
        hashes, title = m.group(1), m.group(2)
        return f'<a id="{gh_slug(title)}"></a>\n\n{hashes} {title}'
    return re.sub(r'^(#{1,6}) (.+)$', repl, text, flags=re.M)


def drop_md_only(text):
    """Drop each paragraph that follows a <!-- not in notebook --> line
    (text meant for tutorial.md only, such as the link to this notebook)."""
    return re.sub(r'<!-- not in notebook -->\n.*?(\n\n|\Z)', '', text,
                  flags=re.DOTALL)


def markdown_cells(text):
    """Split at headings and at '---' rules; convert each piece."""
    text = convert_math(absolute_links(drop_md_only(text)))
    pieces, cur, in_fence = [], [], False
    for line in text.split('\n'):
        if line.startswith('```'):
            in_fence = not in_fence
        if not in_fence and (re.match(r'^#{1,6} ', line) or line == '---'):
            pieces.append('\n'.join(cur))
            cur = [] if line == '---' else [line]
            continue
        cur.append(line)
    pieces.append('\n'.join(cur))
    return [anchor_headings(p.strip('\n')) for p in pieces if p.strip()]


# -------------------------------------------------------------------- code

def is_setup(cmd):
    inp = cmd['in']
    return (inp.startswith(')clear') or '==>' in inp
            or DECL.match(inp) or FUNDEF.match(inp))


def command_output(cmd):
    out = []
    for m in cmd['msgs']:
        if m.startswith('Continuing to read the file'):
            continue
        if m.startswith('>>'):
            _, _, b = m.partition('library code:')
            out += ['>> Error detected within library code:', b.strip()]
        else:
            out.append(m)
    out += cmd['out']
    t = cmd['type']
    if t and not (t == 'Void' and not cmd['out']):
        out.append('Type: ' + t)
    return out


def code_cells(commands):
    """Group the commands of one placeholder into cells."""
    cells, cur = [], []
    for c in commands:
        if is_setup(c):
            cur.append(c)
            continue
        if cur:
            cells.append(cur)
            cur = []
        cells.append([c])
    if cur:
        cells.append(cur)
    result = []
    for group in cells:
        lines = []
        for c in group:
            lines += command_output(c)
        result.append(('\n'.join(c['in'] for c in group), lines))
    return result


# ---------------------------------------------------------------- notebook

def md_cell(i, text):
    return {'cell_type': 'markdown', 'id': f'md{i:03d}', 'metadata': {},
            'source': text.splitlines(True)}


def code_cell(i, src, out_lines):
    outputs = []
    if out_lines:
        outputs.append({'name': 'stdout', 'output_type': 'stream',
                        'text': [l + '\n' for l in out_lines]})
    return {'cell_type': 'code', 'execution_count': None, 'id': f'code{i:03d}',
            'metadata': {}, 'outputs': outputs, 'source': src.splitlines(True)}


def build(src_path, transcripts):
    text = Path(src_path).read_text()
    parsed = {}

    def section(name, sec):
        if name not in parsed:
            f = transcripts / (name + '.out')
            if not f.exists():
                sys.exit(f'error: no transcript {f}')
            parsed[name] = parse(str(f))[0]
        if sec not in parsed[name]:
            sys.exit(f'error: transcript {name} has no section {sec!r}')
        return parsed[name][sec]

    cells, nmd, ncode = [], 0, 0

    def add_md(t):
        nonlocal nmd
        for piece in markdown_cells(t):
            cells.append(md_cell(nmd, piece))
            nmd += 1

    def add_code(src, out):
        nonlocal ncode
        cells.append(code_cell(ncode, src, out))
        ncode += 1

    # The title and opening paragraphs, then the notebook's own set-up.
    head, sep, rest = text.partition('\n---\n')
    if not sep:
        sys.exit('error: no "---" rule after the opening of tutorial.src.md')
    add_md(head)
    add_md(ABOUT)
    add_code(SETUP_COMPILE, [])
    add_code(SETUP_FORMAT, [])

    pos = 0
    for m in PLACEHOLDER.finditer(rest):
        add_md(rest[pos:m.start()])
        commands = []
        for sec in m.group(2).split('+'):
            commands += section(m.group(1), sec)
        for src, out in code_cells(commands):
            add_code(src, out)
        pos = m.end()
    add_md(rest[pos:])

    nb = {'cells': cells,
          'metadata': {'kernelspec': {'display_name': 'FriCAS',
                                      'language': 'spad', 'name': 'jfricas'},
                       'language_info': {'file_extension': '.input',
                                         'mimetype': 'text/plain',
                                         'name': 'spad'}},
          'nbformat': 4, 'nbformat_minor': 5}
    lint(nb)
    return json.dumps(nb, indent=1, sort_keys=True, ensure_ascii=False) + '\n'


def lint(nb):
    """The notebook-side math rules: no GitHub-only delimiters left, and
    balanced $ / $$ in every markdown cell (outside code spans)."""
    bad = []
    for c in nb['cells']:
        if c['cell_type'] != 'markdown':
            continue
        s = ''.join(c['source'])
        if '$`' in s or '```math' in s:
            bad.append(f"{c['id']}: GitHub-only math delimiter")
        plain = re.sub(r'```.*?```', '', s, flags=re.DOTALL)
        plain = re.sub(r'`[^`]*`', '', plain)
        plain = plain.replace('\\$', '')
        if plain.count('$$') % 2 or plain.replace('$$', '').count('$') % 2:
            bad.append(f"{c['id']}: unbalanced $")
    if bad:
        sys.exit('notebook lint:\n  ' + '\n  '.join(bad))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--src', default=TUT / 'tutorial.src.md')
    ap.add_argument('--transcripts', default=TUT / 'transcripts', type=Path)
    ap.add_argument('-o', '--output', default=TUT / 'tutorial.ipynb', type=Path)
    ap.add_argument('--check', action='store_true',
                    help='do not write; exit 1 if the output file would change')
    a = ap.parse_args()
    text = build(a.src, a.transcripts)
    if a.check:
        old = a.output.read_text() if a.output.exists() else ''
        if old == text:
            print(f'{a.output.name}: up to date')
            return
        sys.stdout.writelines(difflib.unified_diff(
            old.splitlines(True), text.splitlines(True), 'committed', 'generated', n=1))
        sys.exit(f'{a.output.name} is out of date; run build_notebook.py')
    a.output.write_text(text)
    n = json.loads(text)['cells']
    print(f'{a.output}: {sum(c["cell_type"] == "code" for c in n)} code cells, '
          f'{sum(c["cell_type"] == "markdown" for c in n)} markdown cells')


if __name__ == '__main__':
    main()
