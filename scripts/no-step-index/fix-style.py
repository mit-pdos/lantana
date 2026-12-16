#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Make the files of the package no-step-index/ pass the checks of the root package.

The package no-step-index/ is developed on the branch agent/no-step-index-theory under its own
lakefile. Built as a library of the root package it is checked with the root's options (the
style linters of Iris-Lean). This script makes the mechanical change that those linters ask
for: a `show` tactic that changes the goal becomes `change`. The positions are read from the
log of a build:

    lake build NoStepIndex > build.log 2>&1
    scripts/no-step-index/fix-style.py build.log

Run it after scripts/no-step-index/modulize.py, when the theory's branch has been merged. The
other findings of the linters are repaired by hand, and a build with --wfail reports any new
one. At the theory's e3875be9, labels-done (63860833) and clean-audit-done (bd5cb897) they were
the same four warnings: an alternative of `first` that is never tried
(Examples/Model/Ghost/OneShot.lean, `valid_shot_op_of_valid_op`: `trivial` alone); `<;>` where
`all_goals` is meant, two warnings (Model/Heap/HeapCam.lean, `op_comm`: `cases x <;> cases y`,
then four `all_goals` lines); a
`<;>` in front of a tactic that meets one goal (Examples/ProgramLogic/Formula/PlainNotKnown.lean:
`cases Ki <;> cases heq`, then `rfl`).
"""
import collections
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')


def main():
    shows = collections.defaultdict(list)
    for log in sys.argv[1:]:
        text = open(log, encoding='utf-8').read()
        for m in re.finditer(r'^warning: (\S+\.lean):(\d+):(\d+): The `show` tactic', text, re.M):
            shows[m.group(1)].append((int(m.group(2)), int(m.group(3))))
    n = 0
    for f, positions in shows.items():
        path = os.path.join(ROOT, f)
        lines = open(path, encoding='utf-8').read().split('\n')
        for line, col in positions:
            s = lines[line - 1]
            if s[col:col + 4] == 'show':
                lines[line - 1] = s[:col] + 'change' + s[col + 4:]
                n += 1
        open(path, 'w', encoding='utf-8').write('\n'.join(lines))
    print('show -> change:', n)


if __name__ == '__main__':
    main()
