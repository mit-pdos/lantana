#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Drop the sections and namespaces that declare nothing from Lean modules, and the `open` and
`variable` lines that no declaration follows; collapse runs of blank lines.

Usage: tidy.py FILE...
"""

import pathlib
import re
import sys

OPEN = re.compile(r"^(section|namespace)\b\s*(\S*)")
END = re.compile(r"^end\b\s*(\S*)")
CTX = re.compile(r"^(open |variable\b|universe |  \S)")


def tidy(lines):
    changed = True
    while changed:
        changed = False
        stack = []
        for i, l in enumerate(lines):
            m = OPEN.match(l)
            if m:
                stack.append([i, False])
                continue
            if END.match(l) and stack:
                start, used = stack.pop()
                if not used and not lines[start].startswith("@[expose]"):
                    body = lines[start + 1:i]
                    if all(not b.strip() or CTX.match(b) or b.startswith("--") for b in body):
                        lines = lines[:start] + lines[i + 1:]
                        changed = True
                        break
                if stack and used:
                    stack[-1][1] = True
                continue
            if l.strip() and not CTX.match(l) and not l.startswith(("@[expose]", "end")):
                if stack:
                    stack[-1][1] = True
    out = []
    for l in lines:
        if not l.strip() and out and not out[-1].strip():
            continue
        out.append(l)
    return out


for f in sys.argv[1:]:
    p = pathlib.Path(f)
    lines = p.read_text(encoding="utf-8").split("\n")
    p.write_text("\n".join(tidy(lines)), encoding="utf-8")
