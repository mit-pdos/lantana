#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Wrap the lines over 100 characters that differ from a base commit.

Usage: wrap_long.py BASE FILE...

A line is broken at the last space before column 100 that precedes `(`, `[`, `{` or `⊢`; the
continuation is indented by 4 after a declaration keyword, by 2 after `variable`, as the line
for a line of binders, and by 2 more otherwise.
"""

import re
import subprocess
import sys

LIMIT = 100
DECL = ("theorem ", "lemma ", "def ", "abbrev ", "instance ", "example ", "omit ", "private ",
        "protected ", "noncomputable ", "@[")


def changed_lines(base, f):
    out = subprocess.run(["git", "diff", "-U0", base, "--", f], capture_output=True, text=True,
                         check=True).stdout
    lines = set()
    for m in re.finditer(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", out, re.M):
        start, count = int(m.group(1)), int(m.group(2) or "1")
        lines.update(range(start, start + count))
    return lines


def wrap(line):
    out = []
    while len(line) > LIMIT:
        indent = len(line) - len(line.lstrip(" "))
        body = line.lstrip(" ")
        cands = [i for i in range(indent + 8, LIMIT)
                 if line[i] == " " and i + 1 < len(line) and line[i + 1] in "([{⊢"]
        if not cands:
            break
        i = cands[-1]
        if body.startswith(DECL):
            cont = 4
        elif body.startswith("variable"):
            cont = 2
        elif body[0] in "([{":
            cont = indent
        else:
            cont = indent + 2
        out.append(line[:i].rstrip())
        line = " " * cont + line[i + 1:]
    out.append(line)
    return out


base = sys.argv[1]
for f in sys.argv[2:]:
    ch = changed_lines(base, f)
    src = open(f, encoding="utf-8").read().split("\n")
    res = []
    for n, l in enumerate(src, 1):
        res.extend(wrap(l) if n in ch and len(l) > LIMIT else [l])
    if res != src:
        open(f, "w", encoding="utf-8").write("\n".join(res))
        print("wrapped", f)
