#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the layering of the package NoStepIndex: the rules R1 to R9.
#
# The critical path, the theory, is Model/ (up to the formula layer of Model/Formula/ and its
# stored masked updates), IProp.lean (a layer of one file: the tower's propositions at the
# ordinals) and ProgramLogic/ (at those propositions, up to the libraries of the calls and of the
# total calls of ProgramLogic/Formula/).  Off the path: the additions to Iris-Lean (Prelude/), which
# the path imports; the notation, the proof-mode instances and the tactics of the general layer
# (ProofMode/); the results of the theory that the interface does not use (Extensions/, in the
# directories of the path that they extend); the libraries on the theory that no theorem of
# Model/ or ProgramLogic/ rests on (Lib/: first-order ghost state and the heap); the instance
# (HeapLang/, with the interface, HeapLang/Sig/, and its libraries); the case studies at the
# interface (Examples/); the tests of the rules of the model (Tests/Model/), of the program logic
# (Tests/ProgramLogic/), of the tactics of HeapLang (Tests/HeapLang/) and of the interface
# (Tests/Interface/); and the witnesses of the limits of the model (Limits/Model/) and of the
# program logic (Limits/ProgramLogic/).  All but the last three are the core; no module of the
# core imports a module of the last three.  "Reaches" is through the import lines, transitively;
# the imports of a module of a dependency are read from its source under ../.lake/packages, and a
# module whose source is not found there (Lean core, Std, ...) is a leaf.
# A language is Iris-Lean's program logic (Iris.ProgramLogic*) or an object language
# (Iris.HeapLang*).
#
#   R1  No module of Model/, of IProp.lean or of Lib/ reaches a module of ProgramLogic/ or of
#       HeapLang/, nor Iris.ProgramLogic* or Iris.HeapLang*, so that the tests of the model may use
#       Lib/; no module of Model/, of IProp.lean or of ProgramLogic/ reaches a module of Lib/.  R1
#       and R2 hold of a directory of Extensions/ as of the directory it extends.  So IProp.lean,
#       the propositions that ProgramLogic/, Lib/ and HeapLang/ are stated at, reaches no module of
#       the package above the model.
#   R2  No module of ProgramLogic/ reaches a module of HeapLang/ or Iris.HeapLang*.  Every module
#       of ProgramLogic/ reaches Iris.ProgramLogic.Language.
#   R3  Every module of HeapLang/ reaches Iris.HeapLang*.
#   R4  No module of Tests/Model/ or Limits/Model/ reaches a language; every module of
#       Tests/ProgramLogic/ or Limits/ProgramLogic/ does; every module of Tests/HeapLang/ reaches
#       Iris.HeapLang*; every module of Examples/ and of Tests/Interface/ reaches the interface,
#       the signature of HeapLang/Sig/Basic.lean.  So a test or a limit of the model holds of the
#       model alone, and a case study and a test of the interface are stated at a signature.
#   R5  No declaration of Model/Knowledge/ or of Extensions/Model/Knowledge/ has a hypothesis
#       Monotone, Antitone or Mono (a binder of one of them, in the text of the files with
#       comments removed), except in Extensions/Model/Knowledge/Monotone.lean, the monotone case,
#       and in le_env_of_monotone of Extensions/Model/Knowledge/Robust.lean, where the monotone
#       map is compared with the envelope.
#   R6  The two foundations are separate in the model.  A module uses *stratification* if it
#       reaches Model/Tower/Rank.lean and *knowledge* if it reaches Model/Knowledge/Knowledge.lean
#       (or is that module).  Every directory of Prelude/ and Model/ has a foundation: in a
#       *common* directory no module uses either, in a directory of *ranks* none uses knowledge,
#       in a directory of *knowledge* none uses stratification, and in a *combined* directory
#       every module uses both.  So the order theory of knowledge (Model/Knowledge/) reaches no
#       rank, the tower, its ghost state and the invariants (Model/Tower/, Model/Ghost/,
#       Model/Inv/) reach no knowledge, and the two meet in Model/Combined/ and Model/Formula/.
#       IProp.lean, the directories of ProgramLogic/, Lib/ and HeapLang/ and those of the
#       examples, the tests and the limits have no foundation: a module there may use either or
#       both.  But each module of Tests/Model/Foundations/, which shows each foundation alone in
#       the model and then both, has the foundation listed for it (FOUNDATIONS) and uses exactly
#       that; a module of that directory that is not listed is a violation, and so is a listed
#       module that does not exist.
#   R7  The two root files.  NoStepIndex/Core.lean imports every module of Prelude/, Model/,
#       ProgramLogic/, ProofMode/, Extensions/, Lib/, HeapLang/ and IProp.lean, and nothing else;
#       NoStepIndex.lean imports NoStepIndex.Core and every module of Examples/, Tests/ and
#       Limits/, and nothing else.  So `lake build` builds every module, and `lake build
#       NoStepIndex.Core` the core alone.
#   R8  Every file of the package (NoStepIndex.lean and the files under NoStepIndex/) is a module
#       of one form: its first token is `module`, every import is `public import`, the imports
#       are followed by the module docstring (`/-!`, after blank lines and line comments only),
#       and a file with declarations is one section, from the first token after its imports to
#       its last, `end`: `@[expose] public section`, or `@[expose] public noncomputable section`
#       for a file whose definitions are noncomputable.  So every declaration is public, and
#       every definition unfolds for an importer.  No line of a file is over 100 characters.
#
#   R9  The critical path holds nothing that the interface does not rest on: every module of
#       Model/, of ProgramLogic/ and IProp.lean is reached by a module of HeapLang/Sig/.  With
#       the table below, which lets a directory of the path import only directories of the path
#       and Prelude/, the path is closed and has no file that only a test or an extension uses.
#
# The layers.  Every other module is in a directory of the table TABLE below (or a subdirectory of
# one), or is a layer of one file at the root of NoStepIndex/ that the table names by its module
# (IProp, for IProp.lean).  The row gives the foundation of the directory (R6), None for a
# directory with none, and the directories that it imports directly besides itself.  The table is
# exact: the check fails when a directory imports one that its row does not name, or names one
# that none of its modules imports.  The table is on direct imports; since it holds of every
# module, it holds transitively.  The foundation of a directory of ranks or of knowledge is a
# bound: such a directory may hold modules that use neither (the predicates that move along a
# polarity, in Model/Knowledge/).  The script prints the table with the number of modules of each
# directory, then the foundations that the modules of each directory with a foundation use, then
# those of the modules of Tests/Model/Foundations/.
#
# Usage, from the package directory: python3 scripts/check-layers.py
import pathlib
import re
import sys

ROOT = pathlib.Path("NoStepIndex")
PACKAGES = pathlib.Path("../.lake/packages")

# The table: directory -> (foundation, the directories it imports besides itself).
TABLE = {
    "Prelude": ("common", set()),
    "Model/Order": ("common", set()),
    "Model/Logic": ("common", {"Prelude"}),
    "Model/Tower": ("ranks", {"Model/Order", "Model/Logic"}),
    "Model/Ghost": ("ranks", {"Model/Tower"}),
    "Model/Inv": ("ranks", {"Prelude", "Model/Logic", "Model/Tower", "Model/Ghost"}),
    "Model/Knowledge": ("knowledge", {"Model/Order"}),
    "Model/Combined": ("combined", {"Model/Tower", "Model/Ghost", "Model/Knowledge"}),
    "Model/Formula": ("combined", {"Model/Inv", "Model/Knowledge", "Model/Combined"}),
    "IProp": (None, {"Model/Inv"}),
    "ProgramLogic/WeakestPre": (None, {"IProp", "Model/Order", "Model/Tower", "Model/Inv"}),
    "ProgramLogic/Knowledge": (None, {"ProgramLogic/WeakestPre", "Model/Order",
                                      "Model/Knowledge", "Model/Combined"}),
    "ProgramLogic/Formula": (None, {"ProgramLogic/Knowledge", "Model/Formula"}),
    "ProofMode": (None, {"Prelude", "Model/Inv", "Model/Formula", "ProgramLogic/WeakestPre"}),
    "Extensions/Model/Knowledge": ("knowledge", {"Model/Knowledge"}),
    "Extensions/Model/Tower": ("ranks", {"Model/Tower"}),
    "Extensions/Model/Formula": ("combined", {"Model/Inv", "Model/Formula",
                                              "Extensions/Model/Knowledge"}),
    "Extensions/ProgramLogic/WeakestPre": (None, {"ProgramLogic/WeakestPre"}),
    "Extensions/ProgramLogic/Knowledge": (None, {"ProgramLogic/Knowledge",
                                                 "Extensions/Model/Knowledge"}),
    "Extensions/ProgramLogic/Formula": (None, {"ProgramLogic/Formula",
                                               "Extensions/Model/Formula"}),
    "Lib": (None, {"IProp", "Model/Ghost"}),
    "Lib/Heap": (None, {"IProp", "Model/Ghost"}),
    "HeapLang": (None, {"Lib", "Lib/Heap", "ProofMode", "ProgramLogic/WeakestPre",
                        "ProgramLogic/Formula", "Model/Ghost", "Model/Formula"}),
    "Examples/TaskQueue": (None, None),
    "Examples": (None, None),
    "Tests/Model": (None, None),
    "Tests/ProgramLogic": (None, None),
    "Tests/HeapLang": (None, None),
    "Tests/Interface": (None, None),
    "Limits/Model": (None, None),
    "Limits/ProgramLogic": (None, None),
}
# R4 and R7: the parts of the package outside the core, and their directories that are of the
# model alone, that reach a language, that reach HeapLang, and that reach the interface.
OUTSIDE = ("Examples", "Tests", "Limits")
OF_MODEL = ("Tests/Model", "Limits/Model")
OF_LANGUAGE = ("Tests/ProgramLogic", "Limits/ProgramLogic")
OF_HEAPLANG = ("Tests/HeapLang",)
OF_INTERFACE = ("Examples", "Examples/TaskQueue", "Tests/Interface")
INTERFACE = "NoStepIndex.HeapLang.Sig.Basic"
# R9: the critical path, and the directory of the interface.
PATH = ("Model", "IProp", "ProgramLogic")
SIG = "NoStepIndex.HeapLang.Sig"
# R7: the two root files.
CORE = "NoStepIndex.Core"
PACKAGE = "NoStepIndex"
# R6: the two markers, the listed directory of the tests, and the foundation of every module of
# it (each uses exactly its own).
RANKS = "NoStepIndex.Model.Tower.Rank"
KNOWLEDGE = "NoStepIndex.Model.Knowledge.Knowledge"
LISTED = "NoStepIndex.Tests.Model.Foundations."
FOUNDATIONS = {
    "NoStepIndex.Tests.Model.Foundations.Storage": "ranks",
    "NoStepIndex.Tests.Model.Foundations.TwoClaims": "knowledge",
    "NoStepIndex.Tests.Model.Foundations.StoredUpdate": "combined",
}
# R5 holds in every file of Model/Knowledge/ but this one, the monotone case, and in every
# declaration of the others but this one: the envelope is above every monotone map below it.
VARIANCE_EXEMPT = "Monotone.lean"
VARIANCE_EXEMPT_DECL = ("Robust.lean", "le_env_of_monotone")
DECL = re.compile(r"(?:theorem|def|abbrev|instance|structure|class|inductive)\s+([^\s({\[:]+)")
VARIANCE = re.compile(r"[({⦃][^(){}\[\]⦃⦄:]*:\s*(?:[\w']+\.)*(?:Monotone|Antitone|Mono)\b"
                      r"|\[\s*(?:[^(){}\[\]⦃⦄:]*:\s*)?(?:[\w']+\.)*(?:Monotone|Antitone|Mono)\b")


def directory(mod):
    """The directory of the table that a module of the package is in, the layer of one file of the
    table that it is, or None."""
    parts = mod.split(".")[1:-1]
    if not parts:
        return mod.split(".")[-1] if mod.split(".")[-1] in TABLE else None
    if parts[:1] == ["HeapLang"]:
        return "HeapLang"
    d = "/".join(parts[:3] if parts[:1] == ["Extensions"] else parts[:2])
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


# R8: the section of a file, and the lines that open or close a section or a namespace.
SECTIONS = (["@[expose]", "public", "section"], ["@[expose]", "public", "noncomputable", "section"])
OPENS = re.compile(r"(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable|meta)\s+)*section\b"
                   r"|namespace\b")


def form(text):
    """How a Lean source departs from the form of R8, or None if it has that form."""
    toks = strip_comments(text).split()
    if toks[:1] != ["module"]:
        return "its first token is not `module`"
    i = 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in ("public", "private", "meta"):
            j += 1
        if toks[j:j + 1] != ["import"]:
            break
        k = j + 1
        while k < len(toks) and re.fullmatch(r"all|[A-Z][\w'.]*", toks[k]):
            k += 1
        if toks[i:j + 1] != ["public", "import"] or toks[j + 1:j + 2] == ["all"]:
            return f"an import that is not `public import`: {' '.join(toks[i:k])}"
        i = k
    body = toks[i:]
    if not body:
        return None
    if body[:3] != SECTIONS[0] and body[:4] != SECTIONS[1]:
        return "the first token after its imports does not open `@[expose] public section`"
    depth = 0
    lines = [ln.strip() for ln in strip_comments(text).split("\n") if ln.strip()]
    for n, ln in enumerate(lines):
        if OPENS.match(ln):
            depth += 1
        elif re.match(r"end\b", ln):
            depth -= 1
            if depth == 0:
                return None if n == len(lines) - 1 and ln == "end" else \
                    "its section does not end at its last line"
    return "its section is not closed"


IMPORT_LINE = re.compile(r"(?:(?:public|private|meta)\s+)*import\b")


def docstring(text):
    """Whether the imports of a Lean source are followed by its module docstring, after blank
    lines and line comments only."""
    for ln in text.split("\n"):
        s = ln.strip()
        if not (s == "" or s == "module" or s.startswith("--") or IMPORT_LINE.match(s)):
            return s.startswith("/-!")
    return False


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
        if mod != CORE:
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
        if allowed is not None and e not in allowed:
            bad.append(f"{mod} ({d}): imports {m} ({e})")
for d, (_, allowed) in TABLE.items():
    for e in sorted((allowed or set()) - edges.get(d, set())):
        bad.append(f"the table lets {d} import {e}, and no module of {d} does")

# R7: the root files import exactly the core, and the core with the examples, the tests and the
# limits.
core = {m for m in package if directory(m) and directory(m).split("/")[0] not in OUTSIDE}
examples = {m for m in package if directory(m) and directory(m).split("/")[0] in OUTSIDE}
for root, want in ((CORE, core), (PACKAGE, {CORE} | examples)):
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

# R8: every file is a module of one form, with its module docstring, and no line is too long.
files = sorted(ROOT.rglob("*.lean")) + [ROOT.with_suffix(".lean")]
for f in files:
    text = f.read_text(encoding="utf-8")
    if (why := form(text)) is not None:
        bad.append(f"R8: {f}: {why}")
    if not docstring(text):
        bad.append(f"R8: {f}: its imports are not followed by its module docstring")
    for n, ln in enumerate(text.split("\n"), 1):
        if len(ln) > 100:
            bad.append(f"R8: {f}:{n}: a line of {len(ln)} characters, over 100")

for mod in package:
    d = directory(mod)
    if d is None:
        continue
    reach = closure(mod)
    d = d.removeprefix("Extensions/")
    in_pkg = {m: (directory(m) or "").removeprefix("Extensions/") or None
              for m in reach if m in pkg}
    lang = language(reach)
    heap = [m for m in lang if under(m, "Iris.HeapLang")]
    if d.split("/")[0] in ("Model", "IProp", "Lib"):
        for m, e in sorted(in_pkg.items()):
            if e and e.split("/")[0] in ("ProgramLogic", "HeapLang"):
                bad.append(f"R1: {mod} reaches {m} ({e})")
        if lang:
            bad.append(f"R1: {mod} reaches {lang[0]}")
    if d.split("/")[0] in ("Model", "IProp", "ProgramLogic"):
        for m, e in sorted(in_pkg.items()):
            if e and e.split("/")[0] == "Lib":
                bad.append(f"R1: {mod} reaches {m} ({e})")
    if d.startswith("ProgramLogic/"):
        for m, e in sorted(in_pkg.items()):
            if e == "HeapLang":
                bad.append(f"R2: {mod} reaches {m} (HeapLang)")
        if heap:
            bad.append(f"R2: {mod} reaches {heap[0]}")
        if "Iris.ProgramLogic.Language" not in reach:
            bad.append(f"R2: {mod} does not reach Iris.ProgramLogic.Language")
    if d == "HeapLang" and not heap:
        bad.append(f"R3: {mod} does not reach Iris.HeapLang")
    if d in OF_MODEL and lang:
        bad.append(f"R4: {mod} reaches {lang[0]}")
    if d in OF_LANGUAGE and not lang:
        bad.append(f"R4: {mod} does not reach a language")
    if d in OF_HEAPLANG and not heap:
        bad.append(f"R4: {mod} does not reach Iris.HeapLang")
    if d in OF_INTERFACE and INTERFACE not in reach:
        bad.append(f"R4: {mod} does not reach the interface ({INTERFACE})")


# R9: the critical path holds nothing that the interface does not rest on.
rests = set()
for mod in package:
    if under(mod, SIG):
        rests |= closure(mod)
path = [m for m in package if (directory(m) or "").split("/")[0] in PATH]
for mod in path:
    if mod not in rests:
        bad.append(f"R9: {mod} is on the critical path, and no module of the interface reaches it")

FOUNDATION = ("common", "ranks", "knowledge", "combined")


def uses(mod):
    """The foundations that a module uses: common, ranks, knowledge or combined."""
    reach = closure(mod) | {mod}
    return FOUNDATION[(RANKS in reach) + 2 * (KNOWLEDGE in reach)]


ALLOWED = {"common": {"common"}, "ranks": {"common", "ranks"},
           "knowledge": {"common", "knowledge"}, "combined": {"combined"}}
used, listed = {}, {}
for mod in package:
    d = directory(mod)
    if mod.startswith(LISTED):
        u = uses(mod)
        listed[u] = listed.get(u, 0) + 1
        want = FOUNDATIONS.get(mod)
        if want is None:
            bad.append(f"R6: {mod}: a module of the listed directory with no foundation listed")
        elif u != want:
            bad.append(f"R6: {mod}: uses {u}, and its foundation is {want}")
    elif d is not None and TABLE[d][0] is not None:
        u, want = uses(mod), TABLE[d][0]
        used.setdefault(d, {})
        used[d][u] = used[d].get(u, 0) + 1
        if u not in ALLOWED[want]:
            bad.append(f"R6: {mod} ({d}, {want}): uses {u}")
for mod in sorted(set(FOUNDATIONS) - pkg):
    bad.append(f"R6: {mod}: listed with a foundation, and not a module of the package")
for d, (want, _) in TABLE.items():
    if want in ("ranks", "knowledge") and not used.get(d, {}).get(want):
        bad.append(f"R6: {d}: a directory of {want} with no module that uses it")
for f in sorted(list((ROOT / "Model" / "Knowledge").glob("*.lean"))
                + list((ROOT / "Extensions" / "Model" / "Knowledge").glob("*.lean"))):
    if f.name == VARIANCE_EXEMPT:
        continue
    text = strip_comments(f.read_text(encoding="utf-8"))
    starts = [m.start() for m in re.finditer(r"^(?=\S)", text, re.M)] + [len(text)]
    decl = None
    for a, b in zip(starts, starts[1:]):
        # a top-level line and the lines under it: a binder may be spread over several lines
        chunk = text[a:b]
        m = DECL.match(chunk)
        decl = m.group(1) if m else None
        if (f.name, decl) == VARIANCE_EXEMPT_DECL:
            continue
        for v in VARIANCE.finditer(chunk):
            n = text.count("\n", 0, a + v.start()) + 1
            found = " ".join(v.group(0).split())
            bad.append(f"R5: {f}:{n}: a hypothesis of variance: {found[:80]}")

print("the layers: each directory, its foundation, its modules, the directories it imports")
for d, (found, allowed) in TABLE.items():
    imp = sorted(allowed if allowed is not None else edges.get(d, set()))
    n = count.get(d, 0)
    print(f"{d + ':':27s} {found or 'any':9s} {n:3d} module{'' if n == 1 else 's'}"
          + (f"  <- {', '.join(imp)}" if imp else ""))
print(f"the root files (R7): {CORE} imports the {len(core)} modules of the core, "
      f"{PACKAGE} imports {CORE} and the {len(examples)} modules of the examples, the tests and "
      f"the limits")
print(f"the form of a module (R8): checked in the {len(files)} files")
print(f"the critical path (R9): {len(path)} modules, each reached by the interface")


def counts(u):
    return ", ".join(f"{u[k]} {k}" for k in FOUNDATION if u.get(k))


print("the foundations that the modules of each directory with a foundation use (R6):")
for d, (want, _) in TABLE.items():
    if want is not None:
        print(f"{d + ':':27s} {counts(used.get(d, {}))}")
LISTED_DIR = "/".join(LISTED.split(".")[1:-1])
print(f"the modules of {LISTED_DIR}/, each with its own foundation (R6):")
print(f"{LISTED_DIR + ':':27s} {counts(listed)}")
for b in bad:
    print("VIOLATION:", b)
print("layering:", "ok" if not bad else "FAILED")
sys.exit(1 if bad else 0)
