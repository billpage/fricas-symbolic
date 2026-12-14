#!/usr/bin/env python3
"""Generate the source of the fricas-symbolic page on wiki.fricas.org.

    python3 tools/wiki/build_wiki_page.py [--version v0.1.0] [-o FILE]
    python3 tools/wiki/build_wiki_page.py --script [-o FILE]

The wiki (MathAction, a ZWiki with FriCAS 1.4.0) compiles \\begin{spad}
blocks and runs \\begin{axiom} blocks when a page is saved or previewed, in
one FriCAS session per page.  The page is built from the template
docs/wiki/page.src.stx (structured text) by replacing

    <<version>>          the release tag, e.g. v0.1.0
    <<spad:PATH>>        a \\begin{spad} block holding the file PATH, unchanged
    <<input:SECTION>>    a \\begin{axiom} block holding the commands of the
                         "-- ==== SECTION" section of docs/tutorial/tutorial.input
                         (comment lines dropped)

so the page runs the release's code and the tutorial's own commands.  The
output goes to build/wiki/page.stx (default); paste it into the wiki's edit
form.  The Spad files are read from the git tag named by --version (with
`git show`), so the page carries the release's files exactly; the template
and the tutorial's commands come from the working tree.

--script writes a FriCAS script instead (compile the files, then the
commands), to check the page's code with run_fricas before pasting it.

TeX.  The wiki typesets results with FriCAS's TeX output and renders all of
a page's formulas in one LaTeX run, so a single LaTeX error leaves every
formula on the page as raw source.  FriCAS 1.4.0's TexFormat escapes only
'%' and '_' in a symbol, so an InputForm result that contains '^' (or one of
& # $ ~ { } and backslash) is invalid LaTeX.  Such commands, found from their
recorded results in docs/tutorial/transcripts/, are wrapped in
")set output tex off / algebra on" and back, so their results show as plain
text.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools' / 'tutorial'))
from parse_run import parse  # noqa: E402

TRANSCRIPT = ROOT / 'docs' / 'tutorial' / 'transcripts' / 'walkthrough.out'
TEX_UNSAFE = set('^&#$~{}\\')
TEX_OFF = [')set output tex off', ')set output algebra on']
TEX_ON = [')set output algebra off', ')set output tex on']
TEMPLATE = ROOT / 'docs' / 'wiki' / 'page.src.stx'
TUTORIAL_INPUT = ROOT / 'docs' / 'tutorial' / 'tutorial.input'
PLACEHOLDER = re.compile(r'^<<(spad|input):([\w./-]+)>>$', re.M)


def input_sections():
    secs, cur = {}, None
    for line in TUTORIAL_INPUT.read_text().split('\n'):
        if line.startswith('-- ===='):
            cur = line[len('-- ===='):].strip()
            secs[cur] = []
        elif cur and line.strip() and not line.startswith('--'):
            secs[cur].append(line)
    return secs


def tex_unsafe_commands():
    """Commands whose recorded result is an InputForm that TexFormat turns
    into invalid LaTeX."""
    secs, _ = parse(str(TRANSCRIPT))
    return {c['in'] for cmds in secs.values() for c in cmds
            if c['type'] == 'InputForm'
            and TEX_UNSAFE & set(''.join(c['out']))}


def with_tex_guard(lines, unsafe):
    out = []
    for line in lines:
        out += TEX_OFF + [line] + TEX_ON if line in unsafe else [line]
    return out


def placeholders():
    return PLACEHOLDER.findall(TEMPLATE.read_text())


def at_ref(ref, path):
    r = subprocess.run(['git', '-C', str(ROOT), 'show', f'{ref}:{path}'],
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit(f'error: git show {ref}:{path}: {r.stderr.strip()}')
    return r.stdout


def build(version):
    secs = input_sections()
    unsafe = tex_unsafe_commands()

    def fill(m):
        kind, arg = m.group(1), m.group(2)
        if kind == 'spad':
            text = at_ref(version, arg).rstrip('\n')
            if '\\end{spad}' in text:
                sys.exit(f'error: {arg} contains \\end{{spad}}')
            return '\\begin{spad}\n' + text + '\n\\end{spad}'
        if arg not in secs:
            sys.exit(f'error: tutorial.input has no section {arg!r}')
        lines = with_tex_guard(secs[arg], unsafe)
        return '\\begin{axiom}\n' + '\n'.join(lines) + '\n\\end{axiom}'

    text = PLACEHOLDER.sub(fill, TEMPLATE.read_text())
    return text.replace('<<version>>', version)


def script(version):
    """Compile the release's files (fetched from GitHub at the tag, so the
    script runs anywhere) and run the page's commands."""
    secs = input_sections()
    out = [')set break resume']
    for kind, arg in placeholders():
        if kind == 'spad':
            name = Path(arg).name
            out.append(f')system curl -sSfo {name} https://raw.githubusercontent.com/'
                       f'billpage/fricas-symbolic/{version}/{arg}')
            out.append(f')compile {name}')
        else:
            out.append(f'-- ==== {arg}')
            out += secs[arg]
    return '\n'.join(out) + '\n'


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--version', default='v0.1.0')
    ap.add_argument('--script', action='store_true')
    ap.add_argument('-o', '--output', type=Path)
    a = ap.parse_args()
    text = script(a.version) if a.script else build(a.version)
    out = a.output or (ROOT / 'build' / 'wiki' /
                       ('page.input' if a.script else 'page.stx'))
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text)
    print(f'{out}: {len(text.splitlines())} lines, {len(text)} bytes')


if __name__ == '__main__':
    main()
