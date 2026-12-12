#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Reindex the classes of the program logic (the mechanical part of its separation).

Usage: pl_reindex.py (--common | --tower) FILE...

The classes of `Lantana.ProgramLogic` were indexed by a world signature `W`. A class that holds
only ghost names and camera memberships is indexed by the ghost signature (`HistGS … W.G`), a
class of the registry of temporal formulas also by the type of levels (`TemporalGS … W.I W.G`),
and a class that holds propositions by the type of propositions (`StateInterp … (IProp W)`,
`LantanaGS … W.I (IProp W)`, `lwp.Hyp Expr Val (IProp W)`).

  --tower   a module stated over the tower: the argument `W` becomes `W.G`, `W.I W.G`,
            `(IProp W)` or `W.I (IProp W)`;
  --common  a module of the program logic restated over the interface: `GF` becomes `G`,
            `Lv G`, `PROP` or `Lv PROP`, and the context `{GF : WorldSig}` the context of the
            logic (`LogicG PROP G Nm K`, the decoder `DecGS PROP K`); `IProp GF`, `GF.G`, `GF.I`
            and `(GF := GF)` become `PROP`, `G`, `Lv` and `(PROP := PROP)`.  The type of levels
            `{Lv : Type _}` is added by hand where a class of the registry needs it.
"""

import pathlib
import re
import sys

# Class name: (number of arguments before the signature, kind).
CLASSES = {
    "HistGS": (3, "G"), "RegGpreS": (3, "IG"), "RegGS": (3, "IG"), "TemporalGS": (3, "IG"),
    "StateInterp": (3, "P"), "TemporalInterp": (3, "P"), "LantanaGS": (4, "IP"),
    "lwp.Iface": (2, "P"), "lwp.Hyp": (2, "P"), "lwp.CallSpec": (2, "P"),
}
CLASS_RE = re.compile(r"(?<![\w.])(%s)(?![\w.'])" % "|".join(re.escape(c) for c in CLASSES))


def token(s, i):
    """The end of the argument token of `s` at `i` (an identifier or a parenthesized term)."""
    if i >= len(s):
        return None
    if s[i] == "(":
        depth = 0
        for j in range(i, len(s)):
            depth += {"(": 1, ")": -1}.get(s[j], 0)
            if depth == 0:
                return j + 1
        return None
    m = re.match(r"[A-Za-z_][\w'.]*", s[i:])
    return i + m.end() if m else None


def new_arg(kind, w, common):
    if common:
        return {"G": "G", "IG": "Lv G", "P": "PROP", "IP": "Lv PROP"}[kind]
    wp = w if re.fullmatch(r"[\w'.]+", w) else f"({w})" if not w.startswith("(") else w
    return {"G": f"{wp}.G", "IG": f"{wp}.I {wp}.G", "P": f"(IProp {w})",
            "IP": f"{wp}.I (IProp {w})"}[kind]


SKIP = {"where", "with", "in", "extends", "G", "PROP", ":=", "fun", "by"}


def reindex(s, common):
    out, pos = [], 0
    for m in CLASS_RE.finditer(s):
        if m.start() < pos or re.search(r"(class|structure|abbrev|def) $", s[:m.start()]):
            continue
        n, kind = CLASSES[m.group(1)]
        i = m.end()
        ok = True
        for _ in range(n + 1):
            if i >= len(s) or s[i] != " ":
                ok = False
                break
            j = token(s, i + 1)
            if j is None:
                ok = False
                break
            last = (i + 1, j)
            i = j
        if not ok:
            continue
        a, b = last
        w = s[a:b]
        if w in SKIP or w.endswith(".G") or w.startswith("(IProp") or w == "Lv":
            continue
        if common and w != "GF":
            continue
        out.append(s[pos:a] + new_arg(kind, w, common))
        pos = b
    out.append(s[pos:])
    return "".join(out)


CTX = "{PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K]"

mode = sys.argv[1]
assert mode in ("--common", "--tower")
for f in sys.argv[2:]:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    s = reindex(s, mode == "--common")
    if mode == "--common":
        s = s.replace("{GF : WorldSig}", CTX)
        s = s.replace("[InvGS GF]", "[DecGS PROP K]")
        s = s.replace("⊢@{IProp GF}", "⊢@{PROP}").replace("⊣⊢@{IProp GF}", "⊣⊢@{PROP}")
        s = s.replace("IProp GF", "PROP")
        s = re.sub(r"\bGF\.G\b", "G", s)
        s = re.sub(r"\bGF\.I\b", "Lv", s)
        s = s.replace("(GF := GF)", "(PROP := PROP)")
    p.write_text(s, encoding="utf-8")
