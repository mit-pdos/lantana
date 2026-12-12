#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Wrap the binder lines of a Lean module at 100 characters.

Usage: wrap_variables.py [--levels] FILE...

A line longer than 100 characters made of a keyword prefix (`variable`, or the indented
continuation of a binder list) and binders `{…}`, `[…]`, `(…)` is broken between binders, the
continuation lines indented by two spaces more than the first (four after a declaration line).
With `--levels`, a binder `{Lv : Type _}` is added after `{Expr State Event : Type}` in the
`variable` lines that do not have it.
"""

import pathlib
import re
import sys


def binders(s):
    out, i, depth, start = [], 0, 0, None
    pairs = {"{": "}", "[": "]", "(": ")"}
    closing = set(pairs.values())
    while i < len(s):
        c = s[i]
        if depth == 0 and c in pairs:
            start = i
        if c in pairs:
            depth += 1
        elif c in closing:
            depth -= 1
            if depth == 0 and start is not None:
                out.append(s[start:i + 1])
                start = None
        elif depth == 0 and not c.isspace():
            return None
        i += 1
    return out if depth == 0 else None


def wrap(line):
    if len(line) <= 100:
        return [line]
    m = re.match(r"^(\s*)(variable )?", line)
    indent, kw = m.group(1), m.group(2) or ""
    bs = binders(line[m.end():])
    if not bs:
        return [line]
    cont = indent + "  "
    out, cur = [], indent + kw + bs[0]
    for b in bs[1:]:
        if len(cur) + 1 + len(b) <= 100:
            cur += " " + b
        else:
            out.append(cur)
            cur = cont + b
    out.append(cur)
    return out


levels = "--levels" in sys.argv[1:]
for f in [a for a in sys.argv[1:] if not a.startswith("--")]:
    p = pathlib.Path(f)
    lines = p.read_text(encoding="utf-8").split("\n")
    new = []
    for ln in lines:
        if levels and ln.startswith("variable {Expr State Event") and "{Lv :" not in ln:
            ln = re.sub(r"\{Expr State Event( \w+)* : Type\}", lambda m: m.group(0) + " {Lv : Type _}", ln, 1)
        new += wrap(ln)
    p.write_text("\n".join(new), encoding="utf-8")
