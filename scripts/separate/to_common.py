#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Restate a module of Lantana's base logic over the common interface (mechanical part).

Usage: to_common.py [--logic] FILE...

Over the tower `IProp I (GRes G) F` or a world signature `GF`, the statements become statements
over `PROP` with `GhostG PROP G` (with `--logic`: `LogicG PROP G Nm K`, and `DecGS PROP K` for
`InvGS GF`); a class indexed by `GF : WorldSig` is indexed by `G : GSig`, `ElemG GF A` becomes
`Ghost.ElemG G A`, and a named argument `(GF := GF)` becomes `(PROP := PROP)`.  What is left
(named arguments of class fields, which take `(G := G)`, ranks) is fixed by hand.
"""

import pathlib
import re
import sys

logic = "--logic" in sys.argv[1:]
files = [a for a in sys.argv[1:] if not a.startswith("--")]
CTX = ("{PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K]" if logic
       else "{PROP : Type _} {G : GSig} [GhostG PROP G]")
CTXU = CTX.replace("{G : GSig}", "{G : GSig.{u}}")

for f in files:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    s = s.replace("{I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}",
                  CTXU)
    s = s.replace("IProp I (GRes G) F", "PROP")
    s = re.sub(r"\(GF : WorldSig(\.\{\w+\})?\)", r"(G : GSig\1)", s)
    s = re.sub(r"\{GF : WorldSig\.\{(\w+)\}\}", lambda m: CTX.replace("{G : GSig}", "{G : GSig.{%s}}" % m.group(1)), s)
    s = s.replace("{GF : WorldSig}", CTX)
    s = s.replace("[InvGS GF]", "[DecGS PROP K]")
    s = re.sub(r"\bElemG GF\b", "Ghost.ElemG G", s)
    s = re.sub(r"\bGF\.G\b", "G", s)
    s = re.sub(r"(\[[A-Z]\w*(?: \w+)*) GF\]", r"\1 G]", s)
    s = re.sub(r"(\[\w+ : [A-Z]\w*(?: \w+)*) GF\]", r"\1 G]", s)
    s = s.replace("⊢@{IProp GF}", "⊢@{PROP}").replace("⊣⊢@{IProp GF}", "⊣⊢@{PROP}")
    s = s.replace("IProp GF", "PROP")
    s = s.replace("(GF := GF)", "(PROP := PROP)")
    p.write_text(s, encoding="utf-8")
