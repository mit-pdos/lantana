#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Restate a module of the trace layer over the common interface (mechanical part).

Usage: trace_common.py FILE...

Over a world signature `GF`, the statements become statements over `PROP` with
`LogicG PROP GS Nm K`, levels `Lv` with `[Level Lv]` (`GF.I`), the cameras `GS` (`GF.G`) and the
decoder `DecGS PROP K` (`InvGS GF`); a running system `SysT Expr State GF` is over `PROP`; the
order lemmas of ranks on levels become those of `Level`; a named argument `(GF := GF)` becomes
`(PROP := PROP)`.  The ghost signature is called `GS`, as `G` names trace properties.  What is
left (the short forms at the rank of a content, labels) is done by hand.
"""

import pathlib
import re
import sys

CTX = ("{Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig} {Nm K : Type _} "
       "[LogicG PROP GS Nm K]")
LEVEL = ("lt_wf lt_trans lt_irrefl le_rfl le_of_lt lt_of_lt_of_le lt_of_le_of_lt le_trans "
         "lt_succ succ_le_of_lt succ_le_iff le_succ zero_le le_max_left le_max_right max_le "
         "max_zero_left max_zero_right lt_succ_iff succ_le_succ_iff max lt_or_le le_or_lt "
         "zero succ le_antisymm not_lt not_le lt_or_eq_of_le").split()

for f in sys.argv[1:]:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    s = s.replace("{GF : WorldSig}", CTX)
    s = s.replace("[InvGS GF]", "[DecGS PROP K]")
    s = re.sub(r"\b(TemporalRegister Expr State Event) GF\b", r"\1 PROP", s)
    s = re.sub(r"\bSysT Expr State GF\b", "SysT Expr State PROP", s)
    s = re.sub(r"\bGF\.G\b", "GS", s)
    s = re.sub(r"\bGF\.I\b", "Lv", s)
    s = s.replace("(IProp GF)", "PROP").replace("IProp GF", "PROP")
    s = s.replace("(GF := GF)", "(PROP := PROP)")
    s = re.sub(r"(?<![\w.])Rank\.(%s)\b" % "|".join(LEVEL), r"Level.\1", s)
    s = re.sub(r"(?<![\w.])Rank\.le_refl\b", "Level.le_of_eq rfl", s)
    p.write_text(s, encoding="utf-8")
