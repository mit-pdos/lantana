#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Break declaration lines longer than 100 characters before their type (` : HasRank ...`).

Usage: wrap_instances.py FILE...
"""

import pathlib
import sys

for f in sys.argv[1:]:
    p = pathlib.Path(f)
    out = []
    for line in p.read_text(encoding="utf-8").split("\n"):
        if len(line) > 100 and line.startswith(("instance", "theorem")):
            i = line.rfind(" : ", 0, line.find(" := ") if " := " in line else len(line))
            if i > 0:
                out += [line[:i] + " :", "    " + line[i + 3:]]
                continue
        out.append(line)
    p.write_text("\n".join(out), encoding="utf-8")
