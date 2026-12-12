#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Break lines longer than 100 characters before a binder (` {`, ` [`, ` (`).

Usage: wrap_binders.py FILE...

A `variable` line continues with an indent of 2, a declaration line with an indent of 4, and a
continuation line keeps its indent.
"""

import pathlib
import re
import sys


def wrap(line):
    if len(line) <= 100:
        return [line]
    lead = len(line) - len(line.lstrip())
    if line.startswith("variable"):
        ind = 2
    elif lead == 0:
        ind = 4
    else:
        ind = lead
    cut = max((m.start() for m in re.finditer(r" [\{\[\(]", line[:101])), default=-1)
    if cut <= lead + 8:
        return [line]
    return [line[:cut]] + wrap(" " * ind + line[cut + 1:])


for f in sys.argv[1:]:
    p = pathlib.Path(f)
    lines = p.read_text(encoding="utf-8").split("\n")
    out = [w for l in lines for w in wrap(l)]
    p.write_text("\n".join(out), encoding="utf-8")
