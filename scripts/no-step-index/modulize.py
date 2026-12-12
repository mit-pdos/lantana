#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Make the files of the package no-step-index/ Lean modules, in place.

Lantana's files are Lean modules, and a module cannot import a file that is not one. The
package no-step-index/ is developed on the branch agent/no-step-index-theory as plain files.
This script is the whole difference between the two forms of a file:

    import A                      module
    import B
                                  public import A
    /-! # Title ... -/            public import B

    <body>                        /-! # Title ... -/

                                  @[expose] public noncomputable section

                                  <body>

                                  end

It is idempotent: a file that starts with `module` is left alone. Run it after merging the
theory's branch (take its version of every file under no-step-index/, then run this):

    scripts/no-step-index/modulize.py [--check] [FILE ...]

With no FILE it treats every .lean file under no-step-index/NoStepIndex and the root file.
`--check` changes nothing and fails if a file is not a module.
"""
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'no-step-index')
SECTION = '@[expose] public noncomputable section'


def convert(text):
    """The module form of a plain file, or None if it is already a module."""
    lines = text.split('\n')
    if any(l.strip() == 'module' for l in lines[:10]):
        return None
    # the header: everything up to the last import (comments between imports stay)
    last = -1
    for i, l in enumerate(lines):
        if l.startswith('import '):
            last = i
        elif l.strip() and not l.startswith('--'):
            break
    header = [('public ' + l) if l.startswith('import ') else l for l in lines[:last + 1]]
    rest = lines[last + 1:]
    while rest and not rest[0].strip():
        rest = rest[1:]
    # the module docstring stays in front of the section
    doc = []
    if rest and rest[0].startswith('/-!'):
        j = 0
        while j < len(rest) and '-/' not in rest[j]:
            j += 1
        doc = rest[:j + 1]
        rest = rest[j + 1:]
        while rest and not rest[0].strip():
            rest = rest[1:]
    while rest and not rest[-1].strip():
        rest.pop()
    out = ['module', '']
    if header:
        out += header + ['']
    if doc:
        out += doc + ['']
    if rest:
        out += [SECTION, ''] + rest + ['', 'end']
    return '\n'.join(out) + '\n'


def files():
    yield os.path.join(ROOT, 'NoStepIndex.lean')
    for d, _, fs in sorted(os.walk(os.path.join(ROOT, 'NoStepIndex'))):
        for f in sorted(fs):
            if f.endswith('.lean'):
                yield os.path.join(d, f)


def main():
    args = sys.argv[1:]
    check = '--check' in args
    paths = [a for a in args if a != '--check'] or list(files())
    changed = bad = 0
    for p in paths:
        text = open(p, encoding='utf-8').read()
        new = convert(text)
        if new is None:
            continue
        if check:
            bad += 1
            print('not a module:', os.path.relpath(p, os.path.join(ROOT, '..')))
        else:
            open(p, 'w', encoding='utf-8').write(new)
            changed += 1
    if check:
        sys.exit(1 if bad else 0)
    print('made modules:', changed)


if __name__ == '__main__':
    main()
