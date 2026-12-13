#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Check that the user's side states and proves at one world.

The library is stated over an interface with five indices (the propositions PROP, a ghost
signature, the names and the labels of the registry, the levels); a user states and proves at one
world GF : WorldSig, with the classes at a world (`HeapGS GF`, `ModelGS Idx GF`, …) and the
entry points at a world (`lwp_adequacy_safety (GF := W)`).  See docs/port-redesign.md, R8 and §7.

The user's side is Lantana/HeapLang/Examples/, Lantana/Budget/HeapLang/Examples/, the verified
system of ToyMach (Lantana/ToyMach/Ranks/ but its forms at a world, AtWorld.lean, and
Lantana/Budget/ToyMach/Ranks/) and LantanaTest/ except LantanaTest/Foundations/ (tests about the
interface itself), and the files of LantanaTest/Foundations/ in FOUNDATIONS_USER.  In its files
the script reports, with file and line:

  (a) a projection `.G` of a world, or `.I` anywhere but the type of a rank: the type of a
      binder or an ascription (`(s : GF.I)`), or the ranks of the registry's entries
      (`RegEntry GF.I Cfg`);
  (b) in a statement (binders and type of a declaration, fields of a class or structure,
      `variable`), a named argument `PROP`, `GS`, `Lv`, `Nm`, `G` at a ghost signature or `K` at
      a label type;
  (c) in a proof, such a named argument other than `(PROP := IProp …)`;
  (d) a name of the interface: `LogicG`, `GhostG`, `MaskG`, `DecGS`, `SoundG`, `Stored`,
      `GRes`, `Label` (applied), `Level`; and a general form `X_gen` of a declaration `X` at a
      world (`ModelGS_gen`, `lwp.CallSpec_gen.family`, `lwp_adequacy_safety_gen`), read off the
      modules in AT_WORLD, outside a `#print` command (which audits a theorem of the library).

User names are not caught: `(K := Int)` is the key type of a ghost map, `(G := gClient)` a
formula.  The files in WORLDS define a world or cameras over a ghost signature and are not read.
The script prints `check-surface: ok` and the number of `(PROP := IProp …)` left in proofs.

Usage: scripts/check-surface.py [--list]
  --list prints every `(PROP := IProp …)` left in a proof.
"""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
USER = ("Lantana/HeapLang/Examples", "Lantana/Budget/HeapLang/Examples", "Lantana/ToyMach/Ranks",
        "Lantana/Budget/ToyMach/Ranks", "LantanaTest")
NOT_USER = ("LantanaTest/Foundations", "Lantana/ToyMach/Ranks/AtWorld")

# Files of LantanaTest/Foundations/ that are on the user's side, with the reason.
FOUNDATIONS_USER = {
    "LantanaTest/Foundations/ClaimsTower.lean":
        "the client of the knowledge of a world: the claims of the loop at a rank of the tower",
    "LantanaTest/Foundations/CallbackTower.lean":
        "the client of the knowledge of a world: the reentrant callback at a closed world with "
        "names, its liveness and its safety",
}

# The modules that define the declarations at a world from their general forms `X_gen`.
AT_WORLD = ("Lantana/BaseLogic/Ranks/AtWorld.lean", "Lantana/ProgramLogic/Ranks/AtWorld.lean",
            "Lantana/Trace/Ranks/AtWorld.lean", "Lantana/HeapLang/Ranks/AtWorld.lean",
            "Lantana/ToyMach/Ranks/AtWorld.lean", "Lantana/HeapLang/Examples/World.lean")

# Files that define a world or cameras over a ghost signature, with the reason.
WORLDS = {
    "Lantana/HeapLang/Examples/Cameras.lean":
        "the cameras `exG` of the examples and the allocation of HeapLang's ghost state, over a "
        "ghost signature and any model: the foundations tests read them at the flat model",
    "Lantana/HeapLang/Examples/World.lean":
        "the closed world `ExFairGF` of the examples: the class `HeapStateGpreS` of `exG` at a "
        "world and the classes of the examples at the closed world",
    "Lantana/ToyMach/Ranks/World.lean":
        "the closed world `ToyGF` of the toy's cameras `toyG`, their instances at it, and adequacy "
        "at it",
    "LantanaTest/Cameras.lean":
        "the cameras `modelG` of the test world and their instances at the closed world",
    "LantanaTest/FUpd.lean":
        "the world `TestGF` with its own labels and its invariant state",
    "LantanaTest/GuaranteeSaved.lean":
        "the world `savedSig` with saved propositions in its ghost state",
}

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|"
    r"local)\s+)*(theorem|lemma|def|abbrev|instance|example|class|structure|inductive|"
    r"variable|omit|include|opaque|axiom)\b")
OTHER = re.compile(
    r"^(?:namespace|section|end|open|attribute|universe|set_option|#\w+|export|"
    r"local notation|notation|macro|syntax|elab|initialize|module|public|import|meta|"
    r"@\[expose\])\b")
SECTION = re.compile(r"[ \t]*(?:section|end|namespace)\b")
LET = re.compile(r"\b(?:let|letI|have|haveI|show|set)\b[^,;]*$")

NAMED = re.compile(r"\((PROP|GS|Lv|Nm|G|K|D) := ((?:[^()]|\((?:[^()]|\([^()]*\))*\))*)\)")
PROJ_G = re.compile(r"(?<![\w.'])(?:[A-Za-z_][\w']*|\([^()]*\))\.G\b")
PROJ_I = re.compile(r"(?<![\w.'])(?:[A-Za-z_][\w']*|\([^()]*\))\.I\b")
NAMES = re.compile(r"(?<![\w'])(?:\w+\.)*(LogicG|GhostG|MaskG|DecGS|SoundG|Stored|GRes|Level)"
                   r"(?![\w'])")
LABEL = re.compile(r"(?<![\w'.])(?:\w+\.)*Label(?![\w'.])\s+(?![\s),:=])")
PRINT = re.compile(r"[ \t]*#print\b")


def general_forms():
    """The general forms `X_gen` that the modules of AT_WORLD give at a world."""
    names = set()
    for rel in AT_WORLD:
        path = ROOT / rel
        if path.is_file():
            names |= set(re.findall(r"(?<![\w'])(\w+_gen)(?![\w'])",
                                    strip_comments(path.read_text(encoding="utf-8"))))
    return names


def strip_comments(text):
    """`text` with its comments blanked, the newlines kept."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth == 0 and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(text[i] if depth == 0 or text[i] == "\n" else " ")
            i += 1
    return "".join(out)


OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"


def modes(text):
    """For each character: 's' in a statement, 'p' in a proof or a definition's body, 'o'
    elsewhere (namespaces, attributes, commands)."""
    out = []
    mode, kind, depth = "o", None, 0
    lines = text.split("\n")
    for line in lines:
        m = DECL.match(line)
        if m:
            mode, kind, depth = "s", m.group(1), 0
        elif OTHER.match(line):
            mode, kind, depth = "o", None, 0
        i = 0
        while i < len(line):
            c = line[i]
            if c in OPEN:
                depth += 1
            elif c in CLOSE:
                depth = max(depth - 1, 0)
            elif mode == "s" and depth == 0 and kind not in ("variable", "omit", "include"):
                if line.startswith(":=", i) and not LET.search(line[:i]):
                    mode = "p"
                elif re.match(r"\bwhere\b", line[i:]) and (i == 0 or not line[i - 1].isalnum()):
                    if kind not in ("class", "structure", "inductive"):
                        mode = "p"
                elif (line.startswith("| ", i) and line[:i].strip() == ""
                      and kind not in ("inductive",)):
                    mode = "p"
            out.append(mode)
            i += 1
        out.append(mode)
    return "".join(out)


def index_arg(name, value):
    """A named argument `(name := value)` names an index of the interface."""
    value = value.strip()
    if name in ("PROP", "GS", "Lv", "Nm", "D"):
        return True
    if name == "G":
        return bool(re.search(r"\.G\b|\bGSig\b|\bexG\b|\bmodelG\b|\btoyG\b", value))
    if name == "K":
        return bool(re.search(r"\bLabel\b", value))
    return False


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def check(path, rel, gen):
    raw = path.read_text(encoding="utf-8")
    text = strip_comments(raw)
    mode = modes(text)
    found, left = [], []

    def report(pos, rule, msg):
        found.append((line_of(text, pos), rule, msg))

    for m in PROJ_G.finditer(text):
        report(m.start(), "a", f"projection `{m.group(0)}` of a world")
    for m in PROJ_I.finditer(text):
        before = text[:m.start()].rstrip()
        if not before.endswith(":") and not before.endswith("RegEntry"):
            report(m.start(), "a", f"`{m.group(0)}` outside the type of a binder")
    for m in NAMED.finditer(text):
        name, value = m.group(1), m.group(2)
        if not index_arg(name, value):
            continue
        where = mode[m.start()] if m.start() < len(mode) else "o"
        if where == "s":
            report(m.start(), "b", f"named index `{m.group(0)}` in a statement")
        elif name == "PROP" and value.strip().startswith("IProp"):
            left.append((line_of(text, m.start()), m.group(0)))
        else:
            report(m.start(), "c", f"named index `{m.group(0)}`")
    for m in NAMES.finditer(text):
        if not SECTION.match(text, text.rfind("\n", 0, m.start()) + 1):
            report(m.start(), "d", f"name of the interface `{m.group(0)}`")
    for m in LABEL.finditer(text):
        report(m.start(), "d", "the label type `Label`")
    for m in gen.finditer(text) if gen else ():
        if not PRINT.match(text, text.rfind("\n", 0, m.start()) + 1):
            report(m.start(), "d", f"general form `{m.group(0)}` (a name of the interface)")
    return found, left


def user_files():
    for d in USER:
        base = ROOT / d
        files = sorted(base.rglob("*.lean"))
        for f in files:
            rel = f.relative_to(ROOT).as_posix()
            if rel not in FOUNDATIONS_USER and any(
                    rel == n + ".lean" or rel.startswith(n + "/") for n in NOT_USER):
                continue
            yield f, rel


def main():
    listing = "--list" in sys.argv[1:]
    bad, left_all, n = [], [], 0
    forms = general_forms()
    gen = re.compile(r"(?<![\w'])(?:\w+\.)*(?:" + "|".join(sorted(map(re.escape, forms))) +
                     r")(?![\w'])(?:\.\w+)*") if forms else None
    for f, rel in user_files():
        if rel in WORLDS:
            continue
        n += 1
        found, left = check(f, rel, gen)
        bad += [(rel, *x) for x in found]
        left_all += [(rel, *x) for x in left]
    for rel in WORLDS:
        if not (ROOT / rel).is_file():
            bad.append((rel, 0, "-", "listed in WORLDS but missing"))
    for rel in FOUNDATIONS_USER:
        if not (ROOT / rel).is_file():
            bad.append((rel, 0, "-", "listed in FOUNDATIONS_USER but missing"))
    for rel in AT_WORLD:
        if not (ROOT / rel).is_file():
            bad.append((rel, 0, "-", "listed in AT_WORLD but missing"))
    if not forms:
        bad.append(("-", 0, "-", "no general form `X_gen` found in the modules of AT_WORLD"))
    for rel, line, rule, msg in sorted(bad):
        print(f"{rel}:{line}: ({rule}) {msg}")
    if listing:
        for rel, line, arg in left_all:
            print(f"{rel}:{line}: {arg}")
    if bad:
        print(f"check-surface: {len(bad)} violation(s) in {n} files")
        return 1
    print(f"check-surface: ok ({n} files, {len(WORLDS)} world files not read; "
          f"{len(left_all)} `(PROP := IProp …)` in proofs)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
