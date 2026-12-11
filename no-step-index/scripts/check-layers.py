#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the layering of the package NoStepIndex (the table "Layers" of README.md).
#
# Every module belongs to a layer, by its directory; the files of Tower/ are divided into the
# model (MODEL below) and the judgment over the model (the others).  A module may import only
# modules of the layers listed for its own layer in ALLOWED:
#
#   Logic, Algebra, Fixpoint   nothing of the package but themselves
#   Inv                        Logic
#   Program                    Fixpoint, Inv (and so Logic)
#   Tower, the model           Logic, Algebra, Fixpoint, Inv, and the two resource interfaces
#                              Program/Heap and Program/Tokens (classes of resources that do
#                              not mention the judgment)
#   Tower, the judgment        everything but Scoped and Examples
#   Scoped                     Logic, Inv, Program
#   Examples                   everything
#
# The check is on direct imports; since it holds for every module, it holds transitively.
# Usage, from the package directory: python3 scripts/check-layers.py
import pathlib
import re
import sys

ROOT = pathlib.Path("NoStepIndex")
MODEL = {"Rank", "World", "IProp", "Registry", "Fits", "HasRank", "RankLe", "Floor", "FitsFix",
         "Descent", "Decoder", "Cut", "Invariants", "Saved", "Block", "Signature", "WorldOrder",
         "Heap", "Tokens", "InvFam"}
INTERFACES = {"Program.Heap", "Program.Tokens"}
ALLOWED = {
    "Logic": {"Logic"},
    "Algebra": {"Algebra"},
    "Fixpoint": {"Fixpoint"},
    "Inv": {"Inv", "Logic"},
    "Program": {"Program", "Fixpoint", "Inv", "Logic"},
    "Tower (model)": {"Tower (model)", "Logic", "Algebra", "Fixpoint", "Inv"},
    "Tower (judgment)": {"Tower (judgment)", "Tower (model)", "Logic", "Algebra", "Fixpoint",
                         "Inv", "Program"},
    "Scoped": {"Scoped", "Logic", "Inv", "Program"},
}


def layer(mod):
    parts = mod.split(".")
    if parts[0] == "Tower":
        return "Tower (model)" if parts[1] in MODEL else "Tower (judgment)"
    return parts[0]


imports = {}
for f in sorted(ROOT.rglob("*.lean")):
    mod = ".".join(f.relative_to(ROOT).with_suffix("").parts)
    imports[mod] = re.findall(r"^import NoStepIndex\.(\S+)", f.read_text(), re.M)

bad = []
count = {}
for mod, deps in sorted(imports.items()):
    lay = layer(mod)
    count[lay] = count.get(lay, 0) + 1
    if lay == "Examples":
        continue
    for d in deps:
        if d not in imports:
            bad.append(f"{mod}: imports {d}, which is not a module of the package")
        elif layer(d) not in ALLOWED[lay] and not (lay == "Tower (model)" and d in INTERFACES):
            bad.append(f"{mod} ({lay}): imports {d} ({layer(d)})")
for mod in sorted(INTERFACES):
    for d in imports.get(mod, []):
        bad.append(f"{mod} (a resource interface): imports {d}; it may import only Iris-Lean")

for lay in ["Logic", "Algebra", "Fixpoint", "Inv", "Program", "Tower (model)",
            "Tower (judgment)", "Scoped", "Examples"]:
    print(f"{lay}: {count.get(lay, 0)} modules")
for b in bad:
    print("VIOLATION:", b)
print("layering:", "ok" if not bad else "FAILED")
sys.exit(1 if bad else 0)
