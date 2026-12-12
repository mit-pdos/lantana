#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Print the rank-side imports a companion under `Lantana/BaseLogic/Ranks/` needs.

Usage: companion_imports.py COMPANION

For the common module `M` of the companion, the companions of the base-logic modules `M`
imports (directly, or through modules that have no companion) are printed, or
`Lantana.BaseLogic.Ranks.IProp` when there is none.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
IMPORT = re.compile(r"^public import (\S+)", re.M)


def path_of(mod):
    return ROOT / (mod.replace(".", "/") + ".lean")


def imports(mod):
    p = path_of(mod)
    return IMPORT.findall(p.read_text(encoding="utf-8")) if p.exists() else []


def companion(mod):
    if not mod.startswith("Lantana.BaseLogic.") or mod.startswith("Lantana.BaseLogic.Ranks"):
        return None
    c = "Lantana.BaseLogic.Ranks." + mod[len("Lantana.BaseLogic."):]
    return c if path_of(c).exists() else None


comp = pathlib.Path(sys.argv[1]).resolve().relative_to(ROOT)
cmod = str(comp.with_suffix("")).replace("/", ".")
common = "Lantana.BaseLogic." + cmod[len("Lantana.BaseLogic.Ranks."):]
found, seen, todo = [], set(), list(imports(common))
while todo:
    m = todo.pop(0)
    if m in seen or not m.startswith("Lantana.BaseLogic"):
        continue
    seen.add(m)
    c = companion(m)
    if c:
        found.append(c)
    elif not m.startswith("Lantana.BaseLogic.Ranks"):
        todo += imports(m)
for m in found or ["Lantana.BaseLogic.Ranks.IProp"]:
    print(f"public import {m}")
