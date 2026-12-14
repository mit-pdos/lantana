#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the layering of the package NoStepIndex: the rules R1 to R7.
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
#   R5  No declaration of Model/Knowledge/ has a hypothesis Monotone, Antitone or Mono (a binder of
#       one of them, in the text of the files with comments removed), except in
#       Model/Knowledge/Monotone.lean, the monotone case, and in le_env_of_monotone of
#       Model/Knowledge/Robust.lean, where the monotone map is compared with the envelope.
#   R6  The two foundations are separate.  A module uses *stratification* if it reaches
#       Model/Tower/Rank.lean and *knowledge* if it reaches Model/Knowledge/Knowledge.lean (or is
#       that module).  Every directory of the theory has a foundation: in a *common* directory no
#       module uses either, in a directory of *ranks* none uses knowledge, in a directory of
#       *knowledge* none uses stratification, and in a *combined* directory every module uses
#       both.  One module has a foundation of its own: ProgramLogic/Coinduction/Closing.lean, of
#       knowledge in a common directory.  The examples may use both, but for the modules of the
#       *listed* directories, the two Foundations/ directories and Examples/ProgramLogic/Modules/:
#       each has the foundation listed for it (FOUNDATIONS) and uses exactly that; a module of a
#       listed directory that is not listed is a violation, and so is a listed module that does
#       not exist.  So a module of Modules/ listed as common (a contract, a client, a provider) is
#       checked to use neither foundation: it is proved at an abstract program logic, and sees no
#       rank and no knowledge.
#   R7  The two root files.  NoStepIndex/Theory.lean imports every module of Model/,
#       ProgramLogic/ and HeapLang/, and nothing else; NoStepIndex.lean imports
#       NoStepIndex.Theory and every module of Examples/, and nothing else.  So `lake build`
#       builds every module, and `lake build NoStepIndex.Theory` the theory alone.
#
# The layers.  Every other module is in a directory of the table TABLE below (or a subdirectory of
# one), whose row gives the foundation of the directory (R6) and the directories that it imports
# directly besides itself.  The table is exact: the check fails when a directory imports one that
# its row does not name, or names one that none of its modules imports.  One edge is taken by one
# module only (ONLY_IN): ProgramLogic/Coinduction/Closing.lean imports Model/Knowledge/.  The
# table is on direct imports; since it holds of every module, it holds transitively.  The
# foundation of a directory of ranks or of knowledge is a bound: such a directory may hold modules
# that use neither (the algebra of the heap in Model/Heap/).  The script prints the table with the
# number of modules of each directory, then the foundations that the modules of each directory
# use, then the listed directories.
#
# Usage, from the package directory: python3 scripts/check-layers.py
import pathlib
import re
import sys

ROOT = pathlib.Path("NoStepIndex")
PACKAGES = pathlib.Path("../.lake/packages")

# The table: directory -> (foundation, the directories it imports besides itself).
TABLE = {
    "Model/Order": ("common", set()),
    "Model/Logic": ("common", set()),
    "Model/Inv": ("common", {"Model/Logic"}),
    "Model/Tower": ("ranks", {"Model/Order", "Model/Logic"}),
    "Model/Ghost": ("ranks", {"Model/Tower"}),
    "Model/InvTower": ("ranks", {"Model/Inv", "Model/Tower", "Model/Ghost"}),
    "Model/Heap": ("ranks", {"Model/Tower", "Model/Ghost"}),
    "Model/Knowledge": ("knowledge", {"Model/Order"}),
    "Model/Combined": ("combined", {"Model/Tower", "Model/Ghost", "Model/Knowledge"}),
    "ProgramLogic/Coinduction": ("common", {"Model/Order", "Model/Knowledge"}),
    "ProgramLogic/Judgment": ("common", {"ProgramLogic/Coinduction", "Model/Order", "Model/Inv"}),
    "ProgramLogic/Ranks": ("ranks", {"ProgramLogic/Judgment", "Model/Tower", "Model/InvTower"}),
    "ProgramLogic/Knowledge": ("knowledge", {"ProgramLogic/Coinduction", "ProgramLogic/Judgment",
                                             "Model/Knowledge"}),
    "ProgramLogic/Combined": ("combined", {"ProgramLogic/Ranks", "ProgramLogic/Knowledge",
                                           "Model/Combined"}),
    "ProgramLogic/Formula": ("combined", {"ProgramLogic/Combined", "ProgramLogic/Knowledge",
                                          "Model/InvTower"}),
    "HeapLang": ("ranks", {"Model/Heap", "ProgramLogic/Judgment", "ProgramLogic/Ranks"}),
    "Examples/Model": (None, None),
    "Examples/ProgramLogic": (None, None),
}
# An edge of the table that one module only may take: (directory, imported directory) -> module.
ONLY_IN = {
    ("ProgramLogic/Coinduction", "Model/Knowledge"): "NoStepIndex.ProgramLogic.Coinduction.Closing",
}
# R7: the two root files.
THEORY = "NoStepIndex.Theory"
PACKAGE = "NoStepIndex"
# R6: the two markers, the module of the theory that has a foundation of its own, the listed
# directories of the examples, and the foundation of every module of them (each uses exactly its
# own).
RANKS = "NoStepIndex.Model.Tower.Rank"
KNOWLEDGE = "NoStepIndex.Model.Knowledge.Knowledge"
FOUNDATION_OF = {"NoStepIndex.ProgramLogic.Coinduction.Closing": "knowledge"}
LISTED = ("NoStepIndex.Examples.Model.Foundations.",
          "NoStepIndex.Examples.ProgramLogic.Foundations.",
          "NoStepIndex.Examples.ProgramLogic.Modules.")
FOUNDATIONS = {
    "NoStepIndex.Examples.Model.Foundations.Storage": "ranks",
    "NoStepIndex.Examples.Model.Foundations.TwoClaims": "knowledge",
    "NoStepIndex.Examples.Model.Foundations.StoredUpdate": "combined",
    "NoStepIndex.Examples.ProgramLogic.Foundations.Callback": "knowledge",
    "NoStepIndex.Examples.ProgramLogic.Foundations.CallbackFlat": "knowledge",
    "NoStepIndex.Examples.ProgramLogic.Foundations.CallbackTower": "combined",
    "NoStepIndex.Examples.ProgramLogic.Foundations.CallbackDecoder": "combined",
    # Libraries verified apart.  The contracts, the registration rule, the facade, the client and
    # the providers with the bodies of their callbacks import only the contracts and the tactics
    # of HeapLang: neither foundation.  The mailbox, a second backend, uses ranks.  The queue
    # library uses ranks, and its task queue of known claims both.  The queue by knowledge, on the
    # formula world, with its registration rule and its links, uses both.
    "NoStepIndex.Examples.ProgramLogic.Modules.Contracts": "common",
    "NoStepIndex.Examples.ProgramLogic.Modules.Registration": "common",
    "NoStepIndex.Examples.ProgramLogic.Modules.Facade": "common",
    "NoStepIndex.Examples.ProgramLogic.Modules.Application": "common",
    "NoStepIndex.Examples.ProgramLogic.Modules.Providers": "common",
    "NoStepIndex.Examples.ProgramLogic.Modules.Mailbox": "ranks",
    "NoStepIndex.Examples.ProgramLogic.Modules.MailboxRun": "ranks",
    "NoStepIndex.Examples.ProgramLogic.Modules.MailboxLink": "ranks",
    "NoStepIndex.Examples.ProgramLogic.Modules.MailboxLimit": "ranks",
    "NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Code": "ranks",
    "NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.Lock": "ranks",
    "NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.LockedQueue": "ranks",
    "NoStepIndex.Examples.ProgramLogic.Modules.QueueLibrary.TaskQueue": "combined",
    "NoStepIndex.Examples.ProgramLogic.Modules.Queue": "combined",
    "NoStepIndex.Examples.ProgramLogic.Modules.QueueRegistration": "combined",
    "NoStepIndex.Examples.ProgramLogic.Modules.QueueLink": "combined",
}
# R5 holds in every file of Model/Knowledge/ but this one, the monotone case, and in every
# declaration of the others but this one: the envelope is above every monotone map below it.
VARIANCE_EXEMPT = "Monotone.lean"
VARIANCE_EXEMPT_DECL = ("Robust.lean", "le_env_of_monotone")
DECL = re.compile(r"(?:theorem|def|abbrev|instance|structure|class|inductive)\s+([^\s({\[:]+)")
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
        if mod != THEORY:
            bad.append(f"{mod}: not in a directory of the table, and not a root file")
        continue
    count[d] = count.get(d, 0) + 1
    for m in imports(mod):
        if not m.startswith("NoStepIndex."):
            continue
        if m not in pkg:
            bad.append(f"{mod}: imports {m}, which is not a module of the package")
            continue
        e = directory(m)
        if e is None:
            bad.append(f"{mod}: imports the root file {m}")
            continue
        if e == d:
            continue
        edges.setdefault(d, set()).add(e)
        allowed = TABLE[d][1]
        if allowed is not None and (e not in allowed
                                    or (d, e) in ONLY_IN and ONLY_IN[(d, e)] != mod):
            where = f" (only {ONLY_IN[(d, e)]} may)" if (d, e) in ONLY_IN else ""
            bad.append(f"{mod} ({d}): imports {m} ({e}){where}")
for d, (_, allowed) in TABLE.items():
    for e in sorted((allowed or set()) - edges.get(d, set())):
        bad.append(f"the table lets {d} import {e}, and no module of {d} does")

# R7: the root files import exactly the theory, and the theory with the examples.
theory = {m for m in package if directory(m) and not directory(m).startswith("Examples/")}
examples = {m for m in package if directory(m) and directory(m).startswith("Examples/")}
for root, want in ((THEORY, theory), (PACKAGE, {THEORY} | examples)):
    got = imports(root)
    if source(root) is None:
        bad.append(f"R7: the root file {root} is missing")
        continue
    for m in sorted(want - set(got)):
        bad.append(f"R7: {root} does not import {m}")
    for m in sorted(set(got) - want):
        bad.append(f"R7: {root} imports {m}, which it should not")
    for m in sorted({m for m in got if got.count(m) > 1}):
        bad.append(f"R7: {root} imports {m} twice")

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



def uses(mod):
    """The foundations that a module uses: common, ranks, knowledge or combined."""
    reach = closure(mod) | {mod}
    return ("common", "ranks", "knowledge", "combined")[(RANKS in reach) + 2 * (KNOWLEDGE in reach)]


ALLOWED = {"common": {"common"}, "ranks": {"common", "ranks"},
           "knowledge": {"common", "knowledge"}, "combined": {"combined"}}
used = {}
for mod in package:
    d = directory(mod)
    if d is None:
        continue
    u = uses(mod)
    used.setdefault(d, {}).setdefault(u, 0)
    used[d][u] += 1
    if mod.startswith(LISTED):
        want = FOUNDATIONS.get(mod)
        if want is None:
            bad.append(f"R6: {mod}: a module of a listed directory with no foundation listed")
        elif u != want:
            bad.append(f"R6: {mod}: uses {u}, and its foundation is {want}")
        continue
    want = FOUNDATION_OF.get(mod, TABLE[d][0])
    if want is not None and u not in (ALLOWED[want] if mod not in FOUNDATION_OF else {want}):
        bad.append(f"R6: {mod} ({d}, {want}): uses {u}")
for mod in sorted(set(FOUNDATIONS) - pkg):
    bad.append(f"R6: {mod}: listed with a foundation, and not a module of the package")
for d, (want, _) in TABLE.items():
    if want in ("ranks", "knowledge") and not used.get(d, {}).get(want):
        bad.append(f"R6: {d}: a directory of {want} with no module that uses it")
for f in sorted((ROOT / "Model" / "Knowledge").glob("*.lean")):
    if f.name == VARIANCE_EXEMPT:
        continue
    decl = None
    for n, line in enumerate(strip_comments(f.read_text(encoding="utf-8")).split("\n"), 1):
        if line[:1] not in ("", " "):
            m = DECL.match(line)
            decl = m.group(1) if m else None
        if VARIANCE.search(line) and (f.name, decl) != VARIANCE_EXEMPT_DECL:
            bad.append(f"R5: {f}:{n}: a hypothesis of variance: {line.strip()[:80]}")

print("the layers: each directory, its foundation, its modules, the directories it imports")
for d, (found, allowed) in TABLE.items():
    imp = sorted(allowed if allowed is not None else edges.get(d, set()))
    imp = [e + (f" ({ONLY_IN[(d, e)].split('.')[-1]}.lean only)" if (d, e) in ONLY_IN else "")
           for e in imp]
    print(f"{d + ':':27s} {found or 'any':9s} {count.get(d, 0):3d} module{"" if count.get(d, 0) == 1 else "s"}"
          + (f"  <- {', '.join(imp)}" if imp else ""))
print(f"the root files (R7): {THEORY} imports the {len(theory)} modules of the theory, "
      f"{PACKAGE} imports {THEORY} and the {len(examples)} examples")
print("the foundations that the modules of each directory use (R6):")
for d in TABLE:
    u = used.get(d, {})
    print(f"{d + ':':27s} " + ", ".join(f"{u[k]} {k}" for k in ("common", "ranks", "knowledge",
                                                              "combined") if u.get(k)))
print("the listed directories, each module with its own foundation (R6):")
for prefix in LISTED:
    u = {}
    for mod in package:
        if mod.startswith(prefix):
            u[uses(mod)] = u.get(uses(mod), 0) + 1
    print(f"{'/'.join(prefix.split('.')[1:-1]) + ':':34s} "
          + ", ".join(f"{u[k]} {k}" for k in ("common", "ranks", "knowledge", "combined")
                      if u.get(k)))
for b in bad:
    print("VIOLATION:", b)
print("layering:", "ok" if not bad else "FAILED")
sys.exit(1 if bad else 0)
