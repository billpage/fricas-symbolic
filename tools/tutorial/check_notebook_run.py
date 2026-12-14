#!/usr/bin/env python3
"""Check docs/tutorial/tutorial.ipynb against a FriCAS run of its own cells.

    python3 tools/tutorial/check_notebook_run.py script [-o FILE]
        write a FriCAS script that runs every code cell, set-up cells
        included, from docs/tutorial/ of a fresh clone, one
        "-- ==== cell ID" section per cell
    python3 tools/tutorial/check_notebook_run.py compare TRANSCRIPT
        compare the transcript of that script (run_fricas output, one-line
        form) cell by cell with the outputs saved in the notebook

jFriCAS sends each line of a cell to FriCAS separately, as )read does, so
running the cells as one script is a check of the notebook's code and its
set-up cells (paths, )cd, )compile, output format) without a Jupyter
kernel.  Expected differences: the names of the pattern variables that
_rule generates (%W, %BO, ...) depend on the session's history; they are
reported separately and do not count.
"""
import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parse_run import parse  # noqa: E402
from build_notebook import command_output, TUT, REPO  # noqa: E402

NB = TUT / 'tutorial.ipynb'
SETUP = ('code000', 'code001')
PATVAR = re.compile(r'%[A-Z]+')


def code_cells():
    nb = json.loads(NB.read_text())
    return [c for c in nb['cells'] if c['cell_type'] == 'code']


def script(ref):
    clone = '/tmp/nbchk/fricas-symbolic'
    lines = [f')system rm -rf {clone} && git clone -q https://github.com/{REPO} {clone}'
             f' && cd {clone} && git checkout -q {ref} && git log --oneline -1',
             f')cd {clone}/docs/tutorial']
    for c in code_cells():
        lines.append(f"-- ==== cell {c['id']}")
        lines += ''.join(c['source']).split('\n')
    lines.append('-- ==== end')
    return '\n'.join(lines) + '\n'


def compare(transcript):
    text = Path(transcript).read_text()
    if not re.search(r'^-- ==== end', text, re.M):
        text += '\n-- ==== end\n'   # the runner does not echo a final comment
        tmp = Path(transcript).with_suffix('.ended')
        tmp.write_text(text)
        transcript = tmp
    secs, _ = parse(str(transcript))
    same = patvar = 0
    bad = []
    for c in code_cells():
        if c['id'] in SETUP:
            continue
        saved = ''.join(c['outputs'][0]['text']) if c['outputs'] else ''
        live = ''.join(l + '\n' for cmd in secs.get('cell ' + c['id'], [])
                       for l in command_output(cmd))
        if live == saved:
            same += 1
        elif PATVAR.sub('%', live) == PATVAR.sub('%', saved):
            patvar += 1
        else:
            bad.append((c['id'], ''.join(c['source']), saved, live))
    for cid, src, saved, live in bad:
        print(f'{cid}: {src!r}\n  saved: {saved!r}\n  live:  {live!r}')
    print(f'{same} cells agree, {patvar} differ only in pattern-variable '
          f'names, {len(bad)} differ')
    errors = text.count('Error detected within library code')
    print(f'library errors in the run: {errors} (7 are intended)')
    sys.exit(1 if bad or errors != 7 else 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='cmd', required=True)
    s = sub.add_parser('script')
    s.add_argument('--ref', default='main',
                   help='commit or branch of the clone (default main)')
    s.add_argument('-o', '--output', type=Path)
    c = sub.add_parser('compare')
    c.add_argument('transcript')
    a = ap.parse_args()
    if a.cmd == 'script':
        out = script(a.ref)
        if a.output:
            a.output.write_text(out)
        else:
            sys.stdout.write(out)
    else:
        compare(a.transcript)


if __name__ == '__main__':
    main()
