#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the layering of the package NoStepIndex:
#   Logic, Algebra, Fixpoint < Inv < Program < Tower < Scoped < Examples.
# * The model part of Tower/ (MODEL below) imports, directly or transitively, no module of
#   Program/ other than the resource interfaces Program/Heap and Program/Tokens. (The class
#   RankEq is in Tower/HasRank.lean; there is no file Tower/RankEq.lean.)
# * Program/ imports no module of Tower/, Scoped/ or Examples/.
# * Fixpoint/ imports no module of Inv/, Program/, Tower/, Scoped/ or Examples/, except the note
#   Fixpoint/Linking.
# Usage, from the package directory: python3 scripts/check-layers.py
import pathlib
import re
import sys

ROOT = pathlib.Path("NoStepIndex")
MODEL = ["Rank", "World", "IProp", "Registry", "Fits", "HasRank", "RankLe", "Floor", "FitsFix",
         "Descent", "Decoder", "Cut", "Invariants", "Saved", "Block", "Signature", "WorldOrder",
         "Heap", "Tokens", "InvFam", "NoUniversalTable"]
INTERFACES = {"Program.Heap", "Program.Tokens"}

# The direct imports of each module of the package, as names relative to NoStepIndex.
imports = {}
for f in sorted(ROOT.rglob("*.lean")):
    mod = ".".join(f.relative_to(ROOT).with_suffix("").parts)
    imports[mod] = re.findall(r"^import NoStepIndex\.(\S+)", f.read_text(), re.M)


def closure(mod):
    seen, todo = set(), list(imports[mod])
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(imports.get(m, []))
    return seen


errors = 0
for name in MODEL:
    mod = "Tower." + name
    if mod not in imports:
        print(f"{mod}: no such file")
        continue
    bad = sorted(m for m in closure(mod) if m.startswith("Program.") and m not in INTERFACES)
    print(f"{mod}: {'ok' if not bad else 'imports ' + ', '.join(bad)}")
    errors += bool(bad)
for mod in sorted(imports):
    top = mod.split(".")[0]
    banned = {"Program": ("Tower.", "Scoped.", "Examples."),
              "Fixpoint": ("Inv.", "Program.", "Tower.", "Scoped.", "Examples.")}.get(top, ())
    bad = sorted(m for m in imports[mod] if m.startswith(banned))
    if bad and mod != "Fixpoint.Linking":
        print(f"{mod}: imports {', '.join(bad)}")
        errors += 1
    elif bad:
        print(f"{mod} (note, allowed): imports {', '.join(bad)}")
print("layering: ok" if errors == 0 else f"layering: {errors} violation(s)")
sys.exit(1 if errors else 0)
