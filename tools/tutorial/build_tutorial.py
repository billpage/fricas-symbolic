#!/usr/bin/env python3
"""Generate docs/tutorial/tutorial.md (and the directory's README.md) from templates.

    python3 tools/tutorial/build_tutorial.py            # write tutorial.md and README.md
    python3 tools/tutorial/build_tutorial.py --check    # fail if either differs

The template (docs/tutorial/tutorial.src.md) is ordinary GitHub markdown with
placeholders of the form

    <!--run:NAME:SECTION-->            one section of transcript NAME
    <!--run:NAME:SECTION+SECTION-->    several sections, in the order given

NAME is the stem of a file in docs/tutorial/transcripts/ (see the README there)
and SECTION is a "-- ==== SECTION" marker in the script that produced it.  Each
placeholder is replaced by a ```text block holding the commands and results of
that section, exactly as FriCAS printed them, with these display rules only:
`)clear` lines, macro definitions, declarations and function definitions are
shown without their (empty) result, warnings ("Warning: ...") are shown, and the
Type line is dropped when it is
Boolean, Void, InputForm or String, or a SymbolicExpression-family type (the
text says what the type is).  No result is ever typed by hand.

docs/tutorial/README.md is built from docs/tutorial/README.src.md: its
<!--abstract--> line becomes the opening of tutorial.src.md, up to the first
"---" rule (title, dates, the notebook link, the contents), with links to
sections of the tutorial ("#...") pointed at tutorial.md and "this document"
read as "the tutorial", so GitHub shows the abstract when the directory is
opened.
"""
import argparse
import difflib
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parse_run import parse  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
TUT = ROOT / 'docs' / 'tutorial'

DECL = re.compile(r"^[A-Za-z0-9_]+ : .* := ")
FUNDEF = re.compile(r"^[A-Za-z0-9_]+\(.*\) : .* == ")
HIDE_TYPES = {'Boolean', 'Void', 'InputForm', 'String'}
HIDE_PREFIXES = ('SymbolicExpression(', 'Symbolic(',
                 'Union(SymbolicExpression(')


def render(section):
    out = []
    for c in section:
        inp = c['in']
        if inp.startswith(')clear'):
            continue
        out.append(inp)
        for m in c['msgs']:
            if m.startswith('Warning:'):
                out.append('   ' + m)
        if '==>' in inp or DECL.match(inp) or FUNDEF.match(inp):
            continue
        for m in c['msgs']:
            if m.startswith('>>'):
                _, _, b = m.partition('library code:')
                out.append('   >> Error detected within library code:')
                out.append('   ' + b.strip())
        for line in c['out']:
            out.append('   ' + line)
        t = c['type']
        if t and t not in HIDE_TYPES and not t.startswith(HIDE_PREFIXES) and c['out']:
            out.append('   Type: ' + t)
    return '\n'.join(out)


def build(src_path, transcripts):
    parsed = {}

    def sections(name):
        if name not in parsed:
            f = transcripts / (name + '.out')
            if not f.exists():
                sys.exit(f'error: no transcript {f}')
            parsed[name] = parse(str(f))[0]
        return parsed[name]

    def fill(m):
        name, wanted = m.group(1), m.group(2).split('+')
        secs = sections(name)
        body = []
        for w in wanted:
            if w not in secs:
                sys.exit(f'error: transcript {name} has no section {w!r}; '
                         f'it has {sorted(secs)}')
            body += secs[w]
        return '```text\n' + render(body) + '\n```'

    return re.sub(r'<!--run:([\w-]+):([\w+-]+)-->', fill,
                  Path(src_path).read_text())


def build_readme(src_path, readme_src):
    head, sep, _ = Path(src_path).read_text().partition('\n---\n')
    if not sep:
        sys.exit('error: no "---" rule after the opening of the tutorial')
    head = re.sub(r'<!--[^>]*-->\n', '', head).strip('\n')
    head = re.sub(r'\]\(#', '](tutorial.md#', head)
    head = head.replace('in this document', 'in [the tutorial](tutorial.md)')
    template = Path(readme_src).read_text()
    if template.count('<!--abstract-->') != 1:
        sys.exit(f'error: {readme_src} needs one <!--abstract--> line')
    return template.replace('<!--abstract-->', head)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--src', default=TUT / 'tutorial.src.md')
    ap.add_argument('--transcripts', default=TUT / 'transcripts', type=Path)
    ap.add_argument('-o', '--output', default=TUT / 'tutorial.md', type=Path)
    ap.add_argument('--readme-src', default=TUT / 'README.src.md', type=Path)
    ap.add_argument('--readme', default=TUT / 'README.md', type=Path)
    ap.add_argument('--check', action='store_true',
                    help='do not write; exit 1 if an output file would change')
    a = ap.parse_args()
    outputs = [(a.output, build(a.src, a.transcripts)),
               (a.readme, build_readme(a.src, a.readme_src))]
    stale = []
    for path, text in outputs:
        if a.check:
            old = path.read_text() if path.exists() else ''
            if old == text:
                print(f'{path.name}: up to date')
                continue
            sys.stdout.writelines(difflib.unified_diff(
                old.splitlines(True), text.splitlines(True), 'committed', 'generated', n=1))
            stale.append(path.name)
        else:
            path.write_text(text)
            print(f'{path}: {len(text.splitlines())} lines')
    if stale:
        sys.exit(f'{", ".join(stale)} out of date; run build_tutorial.py')


if __name__ == '__main__':
    main()
