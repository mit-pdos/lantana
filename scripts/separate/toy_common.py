#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Restate a module of ToyMach or of its budget over the common interface (mechanical part).

Usage: toy_common.py FILE...          the common module
       toy_common.py --ranks FILE...  its companion under Ranks/, which stays over the tower

Over a world signature `GF`, the statements become statements over `PROP` with
`LogicG PROP GS Nm K` and levels `Lv` (`GF.I`), the cameras `GS` (`GF.G`) and the decoder
`DecGS PROP K` (`InvGS GF`); the toy's ghost state is indexed by its cameras
(`ToyGS GS`, `ToyGpreS GS`); a named argument `(GF := GF)` becomes `(PROP := PROP)`.  On the
side of ranks, the toy's ghost state is indexed by `GF.G` and `(GF := GF)` becomes
`(PROP := IProp GF)`.  The guarantees, the stored contents and the rank instances are moved by
hand.
"""

import pathlib
import re
import sys

CTX = "{Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]"


def common(s):
    s = s.replace("{GF : WorldSig}", CTX)
    s = s.replace("[InvGS GF]", "[DecGS PROP K]")
    s = re.sub(r"(?<![\w.])(ToyGS|ToyGpreS) GF\b", r"\1 GS", s)
    s = re.sub(r"\b(ToyGS\.\w+Name) GF\b", r"\1 GS", s)
    s = s.replace("ElemG GF MonoNat", "Ghost.ElemG GS MonoNat")
    s = re.sub(r"\bGF\.G\b", "GS", s)
    s = re.sub(r"\bGF\.I\b", "Lv", s)
    s = s.replace("⊢@{IProp GF}", "⊢@{PROP}")
    s = s.replace("(IProp GF)", "PROP").replace("IProp GF", "PROP")
    s = s.replace("(GF := GF)", "(PROP := PROP)")
    return s


def ranks(s):
    s = re.sub(r"(?<![\w.])(ToyGS|ToyGpreS) GF\b", r"\1 GF.G", s)
    s = re.sub(r"\b(ToyGS\.\w+Name) GF\b", r"\1 GF.G", s)
    s = s.replace("(GF := GF)", "(PROP := IProp GF)")
    return s


args = sys.argv[1:]
conv = common
if args and args[0] == "--ranks":
    conv, args = ranks, args[1:]
for f in args:
    p = pathlib.Path(f)
    p.write_text(conv(p.read_text(encoding="utf-8")), encoding="utf-8")
