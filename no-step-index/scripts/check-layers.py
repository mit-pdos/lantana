#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the layering of the package NoStepIndex: the rules R1 to R5 and the table of the layers.
#
# The package has five parts: the model (Model/), the program logic (ProgramLogic/), the instance
# (HeapLang/), and the examples of the model (Examples/Model/) and of the program logic
# (Examples/ProgramLogic/).  "Reaches" is through the import lines, transitively; the imports of
# a module of a dependency are read from its source under ../.lake/packages, and a module whose
# source is not found there (Lean core, Std, ...) is a leaf.  A language is Iris-Lean's program
# logic (Iris.ProgramLogic*) or an object language (Iris.HeapLang*).
#
#   R1  No module of Model/ reaches a module of ProgramLogic/ or HeapLang/, nor Iris.ProgramLogic*
#       or Iris.HeapLang*.
#   R2  No module of ProgramLogic/ reaches a module of HeapLang/ or Iris.HeapLang*.  Every module
#       of ProgramLogic/ reaches Iris.ProgramLogic.Language, except those of
#       ProgramLogic/Coinduction/.
#   R3  Every module of HeapLang/ reaches Iris.HeapLang*.
#   R4  No module of Examples/Model/ reaches a language; every module of Examples/ProgramLogic/
#       does.
#   R5  A core directory of Model/ imports only core directories of Model/.  A core directory of
#       ProgramLogic/ imports only core directories and the two directories of invariants,
#       Model/Inv/ and Model/InvTower/ (libraries of the model).  The libraries of
#       self-reference, Model/Regimes/, Model/Labels/ and Model/Contracts/, reach
#       Model/Knowledge/ through their imports.  No declaration of Model/Knowledge/ has a
#       hypothesis Monotone, Antitone or Mono (a binder of one of them, in the text of the files
#       with comments removed).
#
# The layers.  Every module is in one of the directories below (or a subdirectory of one), and a
# directory imports directly only itself and the directories listed for it:
#
#   Directory                                   Tier      Imports
#   Model/Order, Model/Logic                    core      nothing of the package
#   Model/Tower                                 core      Model/Order, Model/Logic
#   Model/Ghost                                 core      Model/Tower
#   Model/Knowledge                             core      Model/Order; Model/Tower in Tower.lean
#                                                         only
#   Model/Regimes                               library   Model/Knowledge
#   Model/Labels                                library   Model/Tower, Model/Ghost,
#                                                         Model/Knowledge, Model/Regimes
#   Model/Saved                                 library   Model/Ghost
#   Model/Inv                                   library   Model/Logic
#   Model/InvTower                              library   Model/Inv, Model/Tower, Model/Ghost
#   Model/Contracts                             library   Model/Order, Model/Tower, Model/Regimes
#   Model/Heap                                  library   Model/Tower, Model/Ghost
#   Model/Tokens                                library   Model/Ghost, Model/Heap, Model/InvTower
#   Model/Scoped                                library   Model/Inv, Model/Heap
#   ProgramLogic/Coinduction                    core      Model/Order; Model/Knowledge in
#                                                         Closing.lean only
#   ProgramLogic/Judgment                       core      ProgramLogic/Coinduction, Model/Order,
#                                                         Model/Inv
#   ProgramLogic/Level                          core      ProgramLogic/Judgment, Model/Tower,
#                                                         Model/Ghost, Model/InvTower
#   ProgramLogic/Stored                         library   ProgramLogic/Judgment, ProgramLogic/Level,
#                                                         Model/Regimes
#   ProgramLogic/Knowledge                      library   ProgramLogic/Coinduction,
#                                                         ProgramLogic/Judgment, ProgramLogic/Level,
#                                                         Model/Knowledge, Model/Regimes
#   ProgramLogic/Tokens                         library   ProgramLogic/Knowledge, Model/Tokens
#   ProgramLogic/Scoped                         library   ProgramLogic/Judgment, Model/Scoped,
#                                                         Model/Inv
#   HeapLang                                    instance  Model/Heap, Model/Tokens,
#                                                         ProgramLogic/Judgment, ProgramLogic/Level,
#                                                         ProgramLogic/Scoped
#   Examples/Model, Examples/ProgramLogic       examples  everything (R4 constrains them)
#
# The table is on direct imports; since it holds for every module, it holds transitively.  So
# R5 implies that Model/Tower/ and Model/Ghost/ reach neither Model/Inv/ nor Model/InvTower/
# (whose Cell.lean is the algebra of the registry), and a module of a directory that is not in
# the table, such as the former Model/Algebra/, is a violation.
# Usage, from the package directory: python3 scripts/check-layers.py
import pathlib
import re
import sys

ROOT = pathlib.Path("NoStepIndex")
PACKAGES = pathlib.Path("../.lake/packages")

# The table: directory -> (tier, the directories it may import besides itself).
TABLE = {
    "Model/Order": ("core", set()),
    "Model/Logic": ("core", set()),
    "Model/Tower": ("core", {"Model/Order", "Model/Logic"}),
    "Model/Ghost": ("core", {"Model/Tower"}),
    "Model/Knowledge": ("core", {"Model/Order"}),
    "Model/Regimes": ("library", {"Model/Knowledge"}),
    "Model/Labels": ("library", {"Model/Tower", "Model/Ghost", "Model/Knowledge", "Model/Regimes"}),
    "Model/Saved": ("library", {"Model/Ghost"}),
    "Model/Inv": ("library", {"Model/Logic"}),
    "Model/InvTower": ("library", {"Model/Inv", "Model/Tower", "Model/Ghost"}),
    "Model/Contracts": ("library", {"Model/Order", "Model/Tower", "Model/Regimes"}),
    "Model/Heap": ("library", {"Model/Tower", "Model/Ghost"}),
    "Model/Tokens": ("library", {"Model/Ghost", "Model/Heap", "Model/InvTower"}),
    "Model/Scoped": ("library", {"Model/Inv", "Model/Heap"}),
    "ProgramLogic/Coinduction": ("core", {"Model/Order"}),
    "ProgramLogic/Judgment": ("core", {"ProgramLogic/Coinduction", "Model/Order", "Model/Inv"}),
    "ProgramLogic/Level": ("core", {"ProgramLogic/Judgment", "Model/Tower", "Model/Ghost",
                                    "Model/InvTower"}),
    "ProgramLogic/Stored": ("library", {"ProgramLogic/Judgment", "ProgramLogic/Level",
                                        "Model/Regimes"}),
    "ProgramLogic/Knowledge": ("library", {"ProgramLogic/Coinduction", "ProgramLogic/Judgment",
                                           "ProgramLogic/Level", "Model/Knowledge",
                                           "Model/Regimes"}),
    "ProgramLogic/Tokens": ("library", {"ProgramLogic/Knowledge", "Model/Tokens"}),
    "ProgramLogic/Scoped": ("library", {"ProgramLogic/Judgment", "Model/Scoped", "Model/Inv"}),
    "HeapLang": ("instance", {"Model/Heap", "Model/Tokens", "ProgramLogic/Judgment",
                              "ProgramLogic/Level", "ProgramLogic/Scoped"}),
    "Examples/Model": ("examples", None),
    "Examples/ProgramLogic": ("examples", None),
}
# The two edges that the table allows in one file only: (directory, imported directory) -> module.
ONLY_IN = {
    ("Model/Knowledge", "Model/Tower"): "NoStepIndex.Model.Knowledge.Tower",
    ("ProgramLogic/Coinduction", "Model/Knowledge"): "NoStepIndex.ProgramLogic.Coinduction.Closing",
}
SELF_REFERENCE = ["Model/Regimes", "Model/Labels", "Model/Contracts"]
# The two directories of invariants, libraries that a core directory of ProgramLogic/ may import.
INVARIANTS = {"Model/Inv", "Model/InvTower"}
VARIANCE = re.compile(r"[({⦃][^(){}\[\]⦃⦄:]*:\s*(?:Monotone|Antitone|Mono)\b"
                      r"|\[\s*(?:[^(){}\[\]⦃⦄:]*:\s*)?(?:Monotone|Antitone|Mono)\b")


def directory(mod):
    """The directory of the table that a module of the package is in, or None."""
    parts = mod.split(".")[1:-1]
    if parts[:1] == ["HeapLang"]:
        return "HeapLang"
    d = "/".join(parts[:2])
    return d if d in TABLE else None


def strip_comments(text):
    """The text with its comments (line comments, nested block comments) replaced by spaces,
    newlines kept."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth == 0 and text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i] if depth == 0 or text[i] == "\n" else " ")
            i += 1
    return "".join(out)


def header_imports(text):
    """The modules imported by the header of a Lean source (`module`, `prelude`, then the
    `[public] [meta] import [all] M` lines)."""
    toks = strip_comments(text).split()
    i, out = 0, []
    for kw in ("module", "prelude"):
        if toks[i:i + 1] == [kw]:
            i += 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in ("public", "private", "meta"):
            j += 1
        if j >= len(toks) or toks[j] != "import":
            break
        j += 1
        if toks[j:j + 1] == ["all"]:
            j += 1
        while j < len(toks) and re.fullmatch(r"[A-Z][\w'.]*", toks[j]):
            out.append(toks[j])
            j += 1
        i = j
    return out


# The source roots of the dependencies: every directory of ../.lake/packages, or of one of them,
# that holds a lakefile.
ROOTS = sorted(d for d in list(PACKAGES.glob("*")) + list(PACKAGES.glob("*/*"))
               if d.is_dir() and any((d / f).exists() for f in ("lakefile.toml", "lakefile.lean")))


def source(mod):
    if mod.split(".")[0] == "NoStepIndex":
        f = pathlib.Path(*mod.split(".")).with_suffix(".lean")
        return f if f.is_file() else None
    rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
    for r in ROOTS:
        if (r / rel).is_file():
            return r / rel
    return None


imports_of = {}


def imports(mod):
    if mod not in imports_of:
        f = source(mod)
        imports_of[mod] = header_imports(f.read_text(encoding="utf-8")) if f else []
    return imports_of[mod]


closure_of = {}


def closure(mod):
    """Every module that `mod` reaches through its imports."""
    if mod not in closure_of:
        out = set()
        for m in imports(mod):
            out.add(m)
            out |= closure(m)
        closure_of[mod] = out
    return closure_of[mod]


def under(mod, root):
    return mod == root or mod.startswith(root + ".")


def language(mods):
    return sorted(m for m in mods if under(m, "Iris.ProgramLogic") or under(m, "Iris.HeapLang"))


package = sorted(".".join(f.with_suffix("").parts) for f in ROOT.rglob("*.lean"))
pkg = set(package)
bad = []
count, edges = {}, {}
for mod in package:
    d = directory(mod)
    if d is None:
        bad.append(f"{mod}: not in a directory of the table")
        continue
    count[d] = count.get(d, 0) + 1
    for m in imports(mod):
        if not m.startswith("NoStepIndex."):
            continue
        if m not in pkg:
            bad.append(f"{mod}: imports {m}, which is not a module of the package")
            continue
        e = directory(m)
        if e is None or e == d:
            continue
        edges.setdefault(d, set()).add(e)
        tier, allowed = TABLE[d]
        if allowed is not None and e not in allowed and ONLY_IN.get((d, e)) != mod:
            where = f" (only {ONLY_IN[(d, e)]} may)" if (d, e) in ONLY_IN else ""
            bad.append(f"{mod} ({d}): imports {m} ({e}){where}")
        if tier == "core" and d.startswith("Model/") and not (TABLE[e][0] == "core"
                                                              and e.startswith("Model/")):
            bad.append(f"R5: {mod}: the core directory {d} imports {m}, of the {TABLE[e][0]} {e}")
        if tier == "core" and d.startswith("ProgramLogic/") and TABLE[e][0] != "core" \
                and e not in INVARIANTS:
            bad.append(f"R5: {mod}: the core directory {d} imports {m}, of the {TABLE[e][0]} {e}")

for mod in package:
    d = directory(mod)
    if d is None:
        continue
    reach = closure(mod)
    in_pkg = {m: directory(m) for m in reach if m in pkg}
    lang = language(reach)
    heap = [m for m in lang if under(m, "Iris.HeapLang")]
    if d.startswith("Model/"):
        for m, e in sorted(in_pkg.items()):
            if e and (e.startswith("ProgramLogic/") or e == "HeapLang"):
                bad.append(f"R1: {mod} reaches {m} ({e})")
        if lang:
            bad.append(f"R1: {mod} reaches {lang[0]}")
    if d.startswith("ProgramLogic/"):
        for m, e in sorted(in_pkg.items()):
            if e == "HeapLang":
                bad.append(f"R2: {mod} reaches {m} (HeapLang)")
        if heap:
            bad.append(f"R2: {mod} reaches {heap[0]}")
        if d != "ProgramLogic/Coinduction" and "Iris.ProgramLogic.Language" not in reach:
            bad.append(f"R2: {mod} does not reach Iris.ProgramLogic.Language")
    if d == "HeapLang" and not heap:
        bad.append(f"R3: {mod} does not reach Iris.HeapLang")
    if d == "Examples/Model" and lang:
        bad.append(f"R4: {mod} reaches {lang[0]}")
    if d == "Examples/ProgramLogic" and not lang:
        bad.append(f"R4: {mod} does not reach a language")

for d in SELF_REFERENCE:
    mods = [m for m in package if directory(m) == d]
    if not any(directory(r) == "Model/Knowledge" for m in mods for r in closure(m) if r in pkg):
        bad.append(f"R5: {d} does not reach Model/Knowledge")
for f in sorted((ROOT / "Model" / "Knowledge").glob("*.lean")):
    for n, line in enumerate(strip_comments(f.read_text(encoding="utf-8")).split("\n"), 1):
        if VARIANCE.search(line):
            bad.append(f"R5: {f}:{n}: a hypothesis of variance: {line.strip()[:80]}")

for d, (tier, _) in TABLE.items():
    imp = ", ".join(sorted(edges.get(d, set())))
    print(f"{d + ':':27s} {tier:8s} {count.get(d, 0):3d} modules" + (f"  <- {imp}" if imp else ""))
for b in bad:
    print("VIOLATION:", b)
print("layering:", "ok" if not bad else "FAILED")
sys.exit(1 if bad else 0)
