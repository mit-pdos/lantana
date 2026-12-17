#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Check that the two foundations of the library are separate.

The package no-step-index/ has two foundations, which its own check keeps apart (rule R6 of
no-step-index/scripts/check-layers.py): *stratification*, the ranks of the tower of worlds, and
*consistent knowledge*.  This script checks the same separation in Lantana, with the same
markers: a module *uses stratification* if its imports reach NoStepIndex.Model.Tower.Rank, and it
*uses knowledge* if they reach NoStepIndex.Model.Knowledge.Knowledge.  So a module is *common*
(it uses neither), of *ranks*, of *knowledge* or *combined* (it uses both).

The foundation of a module of Lantana is read off its path:

  * a module under a directory named Ranks/, or a module named Ranks, is of ranks: it does not
    use knowledge;
  * a module under a directory named Knowledge/, or a module named Knowledge, is of knowledge:
    it does not use stratification;
  * a module under a directory named Combined/ is combined: it uses both;
  * every other module is common: it uses neither.

So the theory that is stated without ranks and without knowledge, the program logic of `lWP`
with the model of its obligations, is in the common part; what needs the tower is under Ranks/,
what needs knowledge under Knowledge/, and the two meet only under Combined/.  A directory Ranks/
has a module that uses stratification, and a directory Knowledge/ one that uses knowledge.

Not checked by path:

  * the aggregators (Lantana, and Lantana.L for a layer L), which import a layer but for its
    parts of knowledge and combined: these have entries of their own (L.Knowledge,
    L.Combined), so that a module of ranks may import Lantana.L;
  * the examples (a directory Examples/ of Lantana, and LantanaTest) and the verified systems
    (a directory System/ of Lantana), developments at one world, which may use both
    foundations; the examples and tests listed in FOUNDATIONS are checked against the
    foundation listed.

PENDING lists parts of the library that are exempt from the separation: their modules may use
stratification wherever they are, and never knowledge.  The script prints how many modules are
pending; with --strict a pending module is a violation.

Usage: scripts/check-foundations.py [--strict] [--list]
  --list prints the foundation that every module uses.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCES = {"Lantana": ROOT, "LantanaTest": ROOT, "NoStepIndex": ROOT / "no-step-index"}
RANKS = "NoStepIndex.Model.Tower.Rank"
KNOWLEDGE = "NoStepIndex.Model.Knowledge.Knowledge"
NAMES = ("common", "ranks", "knowledge", "combined")
MARKED = {"Ranks": "ranks", "Knowledge": "knowledge", "Combined": "combined"}

# The layers of the library (scripts/check-imports.sh): Lantana.L aggregates the layer L.
LAYERS = ("Init", "Prelude", "Temporal", "Algebra", "BaseLogic", "ProgramLogic", "Trace",
          "Budget", "HeapLang", "ToyMach", "Examples")

# Parts of the library exempt from the separation (module prefixes); there are none.
PENDING = ()

# Examples with a foundation of their own: the two routes and their meeting, as in the package's
# Examples/*/Foundations/.
FOUNDATIONS = {
    "Lantana.Examples.Foundations.Claims": "knowledge",
    "Lantana.Examples.Foundations.ClaimsFlat": "knowledge",
    "Lantana.Examples.Foundations.ClaimsTower": "combined",
    "Lantana.Examples.Foundations.Storage": "ranks",
    "Lantana.Examples.Foundations.Callback": "knowledge",
    "Lantana.Examples.Foundations.CallbackFlat": "knowledge",
    "Lantana.Examples.Foundations.CallbackTower": "combined",
    "Lantana.Examples.Foundations.FormulaCallback": "combined",
    "Lantana.HeapLang.Examples.QueueEnvelope": "ranks",
    "Lantana.HeapLang.Examples.QueueClient": "ranks",
    "Lantana.HeapLang.Examples.QueueProviders": "ranks",
    "Lantana.HeapLang.Examples.QueueClaims": "combined",
    "Lantana.HeapLang.Examples.QueueClaimsClient": "combined",
}


def strip_comments(text):
    """`text` without its comments (`--` to the end of the line, nested `/- -/`)."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth == 0 and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i] if depth == 0 or text[i] == "\n" else " ")
            i += 1
    return "".join(out)


def header_imports(text):
    """The modules imported by the header of a Lean source."""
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


def source(mod):
    base = SOURCES.get(mod.split(".")[0])
    if base is None:
        return None
    f = base / pathlib.Path(*mod.split(".")).with_suffix(".lean")
    return f if f.is_file() else None


imports_of, closure_of = {}, {}


def imports(mod):
    if mod not in imports_of:
        f = source(mod)
        imports_of[mod] = header_imports(f.read_text(encoding="utf-8")) if f else []
    return imports_of[mod]


def closure(mod):
    """Every module that `mod` reaches through its imports."""
    if mod not in closure_of:
        out = set()
        for m in imports(mod):
            out.add(m)
            out |= closure(m)
        closure_of[mod] = out
    return closure_of[mod]


def uses(mod):
    reach = closure(mod) | {mod}
    return NAMES[(RANKS in reach) + 2 * (KNOWLEDGE in reach)]


def modules(top):
    base = SOURCES[top]
    found = [base / (top + ".lean")] if (base / (top + ".lean")).is_file() else []
    found += sorted((base / top).rglob("*.lean"))
    return [".".join(f.relative_to(base).with_suffix("").parts) for f in found]


def declared(mod):
    """The foundation that the path of a module of Lantana declares."""
    for part in mod.split(".")[1:]:
        if part in MARKED:
            return MARKED[part]
    return "common"


def aggregator(mod):
    parts = mod.split(".")
    return mod == "Lantana" or (len(parts) == 2 and parts[1] in LAYERS)


DEVELOPMENTS = ("Examples", "System")


def example(mod):
    return any(p in DEVELOPMENTS for p in mod.split(".")[1:])


def pending(mod):
    return any(mod == p or mod.startswith(p + ".") for p in PENDING)


def group(mod):
    """The directory a module is counted under: its layer and its marked directories."""
    parts = mod.split(".")
    if len(parts) < 2:
        return parts[0]
    out = [parts[1]] if len(parts) > 2 or parts[1] in LAYERS else ["(root)"]
    if len(parts) > 3 and parts[1] == "Budget":
        out.append(parts[2])
    out += [p for p in parts[2:-1] if p in MARKED or p in DEVELOPMENTS]
    return "/".join(dict.fromkeys(out))


ALLOWED = {"common": {"common"}, "ranks": {"common", "ranks"},
           "knowledge": {"common", "knowledge"}, "combined": {"combined"}}

strict = "--strict" in sys.argv[1:]
listing = "--list" in sys.argv[1:]
bad, table, waiting = [], {}, []
marked_dirs = {}
for mod in modules("Lantana"):
    u = uses(mod)
    table.setdefault(group(mod), {}).setdefault(u, 0)
    table[group(mod)][u] += 1
    if listing:
        print(f"{u:9s} {mod}")
    want = declared(mod)
    parts = mod.split(".")
    for i, part in enumerate(parts[1:], 1):
        if part in ("Ranks", "Knowledge"):
            marked_dirs.setdefault(".".join(parts[:i + 1]), set()).add(u)
    if mod in FOUNDATIONS:
        if u != FOUNDATIONS[mod]:
            bad.append(f"{mod}: an example of the foundation {FOUNDATIONS[mod]}, uses {u}")
        continue
    if aggregator(mod) or example(mod):
        continue
    if u in ALLOWED[want]:
        continue
    if pending(mod) and want == "common" and u == "ranks":
        waiting.append(mod)
        continue
    bad.append(f"{mod}: declared {want} by its path, uses {u}")
for d, us in sorted(marked_dirs.items()):
    want = MARKED[d.split(".")[-1]]
    if want not in us:
        bad.append(f"{d}: a directory of {want} with no module that uses it")

library = set(modules("Lantana"))
tests = set(modules("LantanaTest"))
for mod in sorted(tests):
    u = uses(mod)
    table.setdefault("LantanaTest", {}).setdefault(u, 0)
    table["LantanaTest"][u] += 1
    if listing:
        print(f"{u:9s} {mod}")
    want = FOUNDATIONS.get(mod)
    if want is not None and u != want:
        bad.append(f"{mod}: a test of the foundation {want}, uses {u}")
for mod in sorted(set(FOUNDATIONS) - tests - library):
    bad.append(f"{mod}: listed with a foundation, and not a module")

print("the foundations that the modules of each part use:")
for g in sorted(table):
    print(f"  {g + ':':34s} " + ", ".join(f"{table[g][k]} {k}" for k in NAMES if table[g].get(k)))
if waiting:
    parts = sorted({".".join(m.split(".")[:2]) for m in waiting})
    print(f"pending: {len(waiting)} modules stated over the tower outside Ranks/ "
          f"(in {', '.join(parts)})")
    if strict:
        bad += [f"{m}: pending, uses ranks outside Ranks/" for m in waiting]
for b in bad:
    print("VIOLATION:", b)
print("check-foundations:", "ok" if not bad else "FAILED")
sys.exit(1 if bad else 0)
