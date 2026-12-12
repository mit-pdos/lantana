#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Restate tower-side declarations against base-logic classes indexed by ghost signatures.

Usage: to_ranks.py [--classes C1,C2,...] FILE...

A class of the base logic indexed by `G : GSig` is applied to `GF.G` instead of `GF`
(`[OSatGS GF]` becomes `[OSatGS GF.G]`), and a named argument `(GF := GF)` of a declaration of
the base logic becomes `(PROP := IProp GF)`.  Named arguments of other declarations, and the
classes still indexed by `GF`, are fixed by hand.
"""

import pathlib
import re
import sys

CLASSES = ["GhostMapPG", "InvHeapGpreS", "InvHeapGS", "MonoListPG", "LockLevelG", "ModelGpreS",
           "ModelGS", "OSatGpreS", "OSatGS", "MHistGS", "MHistGpreS", "OWitGpreS", "OWitGS",
           "OFairGpreS", "OFairGS", "OForestGpreS", "OForestGS", "genHeapGS", "GhostVarG",
           "MonoNatG", "MonoZG", "MonoListG", "GhostMapG", "CInvG", "LockLevelG"]

args = sys.argv[1:]
if args and args[0] == "--classes":
    CLASSES = args[1].split(",")
    args = args[2:]

CLASS_RE = re.compile(r"\[((?:\w+ : )?(?:%s)\b[^\]]*?)\bGF\b(?!\.)" % "|".join(CLASSES))

for f in args:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    while True:
        t = CLASS_RE.sub(r"[\1GF.G", s)
        if t == s:
            break
        s = t
    s = s.replace("(GF := GF)", "(PROP := IProp GF)")
    p.write_text(s, encoding="utf-8")
