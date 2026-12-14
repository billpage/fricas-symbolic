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
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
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

    def fill(m):
        kind, arg = m.group(1), m.group(2)
        if kind == 'spad':
            text = at_ref(version, arg).rstrip('\n')
            if '\\end{spad}' in text:
                sys.exit(f'error: {arg} contains \\end{{spad}}')
            return '\\begin{spad}\n' + text + '\n\\end{spad}'
        if arg not in secs:
            sys.exit(f'error: tutorial.input has no section {arg!r}')
        return '\\begin{axiom}\n' + '\n'.join(secs[arg]) + '\n\\end{axiom}'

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
