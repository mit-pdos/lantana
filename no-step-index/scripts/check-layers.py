#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the layering of the package NoStepIndex (the table "Layers" of README.md).
#
# The package has four parts, and a module may import only what is listed for its own part:
#
#   Core/      the core theory.  It imports nothing of Lang/, Lib/ and Examples/.  Inside it:
#     Core/Logic, Core/Algebra, Core/Fixpoint   nothing of the package but themselves
#     Core/Inv                                  Core/Logic
#     Core/Program                              Core/Fixpoint, Core/Inv (and so Core/Logic)
#     Core/Tower, the model                     Core/Logic, Core/Algebra, Core/Fixpoint, Core/Inv
#                                               (the files MODEL below; nothing of the judgment)
#     Core/Tower, the judgment                  all of Core/
#   Lang/      the heap and the object language: Core/ and Lang/
#   Lib/X/     a library: Core/ and Lib/X/ itself; Lang/ only for the libraries of USES_LANG;
#              another library only where LIB_DEPS lists it
#   Examples/  everything
#
# The check is on direct imports; since it holds for every module, it holds transitively.
# Usage, from the package directory: python3 scripts/check-layers.py
import pathlib
import re
import sys

ROOT = pathlib.Path("NoStepIndex")
MODEL = {"Rank", "World", "IProp", "Registry", "Fits", "HasRank", "RankLe", "Floor", "FitsFix",
         "Decoder", "Cut", "Invariants", "WorldOrder"}
CORE = ["Core/Logic", "Core/Algebra", "Core/Fixpoint", "Core/Inv", "Core/Program",
        "Core/Tower (model)", "Core/Tower (judgment)"]
ALLOWED = {
    "Core/Logic": {"Core/Logic"},
    "Core/Algebra": {"Core/Algebra"},
    "Core/Fixpoint": {"Core/Fixpoint"},
    "Core/Inv": {"Core/Inv", "Core/Logic"},
    "Core/Program": {"Core/Program", "Core/Fixpoint", "Core/Inv", "Core/Logic"},
    "Core/Tower (model)": {"Core/Tower (model)", "Core/Logic", "Core/Algebra", "Core/Fixpoint",
                           "Core/Inv"},
    "Core/Tower (judgment)": set(CORE),
    "Lang": set(CORE) | {"Lang"},
}
# The libraries; the instances of consistent knowledge (Lib/Knowledge/Instances.lean) are the
# only place where two libraries meet.
LIBS = ["Labels", "Tokens", "Stored", "Contracts", "Knowledge", "Scoped"]
USES_LANG = {"Tokens", "Scoped"}
LIB_DEPS = {"Knowledge": {"Labels", "Contracts"}, "Stored": {"Knowledge"}}
for lib in LIBS:
    ALLOWED[f"Lib/{lib}"] = (set(CORE) | {f"Lib/{lib}"}
                             | ({"Lang"} if lib in USES_LANG else set())
                             | {f"Lib/{d}" for d in LIB_DEPS.get(lib, ())})


def layer(mod):
    parts = mod.split(".")
    if parts[0] == "Core":
        if parts[1] == "Tower":
            return "Core/Tower (model)" if parts[2] in MODEL else "Core/Tower (judgment)"
        return f"Core/{parts[1]}"
    if parts[0] == "Lib":
        return f"Lib/{parts[1]}"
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
    if lay not in ALLOWED:
        bad.append(f"{mod}: not in a known part of the package ({lay})")
        continue
    for d in deps:
        if d not in imports:
            bad.append(f"{mod}: imports {d}, which is not a module of the package")
        elif layer(d) not in ALLOWED[lay]:
            bad.append(f"{mod} ({lay}): imports {d} ({layer(d)})")

for lay in CORE + ["Lang"] + [f"Lib/{lib}" for lib in LIBS] + ["Examples"]:
    print(f"{lay}: {count.get(lay, 0)} modules")
for b in bad:
    print("VIOLATION:", b)
print("layering:", "ok" if not bad else "FAILED")
sys.exit(1 if bad else 0)
