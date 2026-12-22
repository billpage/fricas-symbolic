#!/usr/bin/env python3
"""Count the constructors of a FriCAS build that inherit from another domain.

Usage: survey_add_forms.py BUILD/src/algebra

Reads slot 5 (the add-domain) of the template in each NRLIB, and counts
the functions that the constructor defines itself.  Default packages
(names ending in &) are left out.
"""
import glob
import os
import re
import sys


def entries(text, count):
    """First `count` entries of the Lisp vector whose body is `text`."""
    out, i = [], 0
    while len(out) < count and i < len(text):
        c = text[i]
        if c.isspace() or c == "'":
            i += 1
        elif c == '(':
            depth, j = 0, i
            while True:
                depth += {'(': 1, ')': -1}.get(text[j], 0)
                j += 1
                if depth == 0:
                    break
            out.append(re.sub(r'\s+', ' ', text[i:j]))
            i = j
        elif c == ')':
            break
        else:
            j = i
            while not text[j].isspace() and text[j] != ')':
                j += 1
            out.append(text[i:j])
            i = j
    return out


def main(algebra):
    total, inherit, short = 0, 0, []
    for d in sorted(glob.glob(os.path.join(algebra, '*.NRLIB'))):
        abbrev = os.path.basename(d)[:-len('.NRLIB')]
        path = os.path.join(d, abbrev + '.lsp')
        if not os.path.exists(path):
            continue
        s = open(path, errors='replace').read()
        m = re.search(r"MAKEPROP\s+'\|?([^|\s]+)\|?\s+'\|infovec\|\s*"
                      r"\(LIST\s*'#\((.*)", s, re.S)
        if not m or m.group(1).endswith('&'):
            continue
        total += 1
        template = entries(m.group(2), 6)
        if len(template) > 5 and template[5] != 'NIL':
            inherit += 1
            if '(SDEFUN ' not in s:
                short.append(m.group(1))
    print('constructors:', total)
    print('with an add-domain:', inherit)
    print('of these without a function of their own:', len(short))
    print(' '.join(short))


main(sys.argv[1])
