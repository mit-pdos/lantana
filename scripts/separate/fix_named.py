#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Fix the named arguments `(GF := W)` that a build log reports as invalid.

Usage: fix_named.py LOG

For every error `Invalid argument name `GF` for function `F`` at FILE:LINE:COL, the argument
`(GF := W)` at that place becomes `(G := W.G)` when `F` is indexed by a ghost signature only (a
constructor `…GS.ofName(s)` or a field of a class of ghost names), and `(PROP := IProp W)`
otherwise.
"""

import pathlib
import re
import sys

ERR = re.compile(r"^error: (\S+?):(\d+):(\d+): Invalid argument name `GF` for function `([^`]+)`")
G_ONLY = re.compile(r"(GS|GpreS|G)\.(ofNames?|\w*[Nn]ame\w*|witGS|\w+G)$")

edits = {}
for line in pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
    m = ERR.match(line)
    if m:
        edits.setdefault(m.group(1), []).append((int(m.group(2)), int(m.group(3)), m.group(4)))

for f, items in edits.items():
    p = pathlib.Path(f)
    lines = p.read_text(encoding="utf-8").split("\n")
    for ln, col, fn in sorted(items, reverse=True):
        s = lines[ln - 1]
        best = None
        for m in re.finditer(r"\(GF := ([^()]+|\([^()]*\))\)", s):
            if best is None or abs(m.start() - col) < abs(best.start() - col):
                best = m
        if best is None:
            print(f"{f}:{ln}: no (GF := …) for {fn}")
            continue
        w = best.group(1)
        if G_ONLY.search(fn):
            new = f"(G := {w}.G)" if re.fullmatch(r"[\w.]+", w) else f"(G := ({w}).G)"
        else:
            new = f"(PROP := IProp {w})"
        lines[ln - 1] = s[:best.start()] + new + s[best.end():]
    p.write_text("\n".join(lines), encoding="utf-8")
