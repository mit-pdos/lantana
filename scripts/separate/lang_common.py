#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Restate a module of a language or of the budget framework over the common interface
(mechanical part).

Usage: lang_common.py FILE...

Over a world signature `GF`, the statements become statements over `PROP` with
`LogicG PROP GS Nm K` and levels `Lv` (`GF.I`), the cameras `GS` (`GF.G`) and the decoder
`DecGS PROP K` (`InvGS GF`); the ghost state of HeapLang is indexed by `Lv GS` (`HeapGS`) or
`GS` (`HeapStateGS`); a named argument `(GF := GF)` becomes `(PROP := PROP)`, or `(G := GS)` for
the ghost name of the thread map.  The ghost signature is called `GS`, as `G` names bills.  The
rank instances are moved by hand.
"""

import pathlib
import re
import sys

CTX = "{Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]"

for f in sys.argv[1:]:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    s = s.replace("{GF : WorldSig}", CTX)
    s = s.replace("[InvGS GF]", "[DecGS PROP K]")
    s = re.sub(r"(?<![\w.])HeapGS GF\b", "HeapGS Lv GS", s)
    s = re.sub(r"(?<![\w.])HeapStateGS GF\b", "HeapStateGS GS", s)
    s = s.replace("HeapStateGS.threadMapName (GF := GF)", "HeapStateGS.threadMapName (G := GS)")
    s = re.sub(r"\bGF\.G\b", "GS", s)
    s = re.sub(r"\bGF\.I\b", "Lv", s)
    s = s.replace("⊢@{IProp GF}", "⊢@{PROP}")
    s = s.replace("(IProp GF)", "PROP").replace("IProp GF", "PROP")
    s = s.replace("(GF := GF)", "(PROP := PROP)")
    p.write_text(s, encoding="utf-8")
