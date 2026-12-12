#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Adapt a module stated over the tower to the separated HeapLang and budget framework (the
mechanical part).

Usage: lang_downstream.py FILE...

  * a module that imports a common module of HeapLang (of the budget's core, of the budget of
    HeapLang) also imports its tower side `Lantana.HeapLang.Ranks` (`Lantana.Budget.Core.Ranks`,
    both), unless another import re-exports it;
  * the ghost state of HeapLang is reindexed: `HeapGS W` becomes `HeapGS W.I W.G` and
    `HeapStateGS W` becomes `HeapStateGS W.G`.

Named arguments `(GF := W)` are then fixed from the build log by `fix_named.py`.
"""

import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
BUDGET_HEAPLANG = r"Lantana\.Budget\.HeapLang(\.ProofMode|\.Size)?"
SIDES = {"Lantana.HeapLang.Ranks":
         re.compile(r"Lantana\.HeapLang(\.(?!Examples\b|Ranks\b)[\w.]+)?|" + BUDGET_HEAPLANG),
         "Lantana.Budget.Core.Ranks":
         re.compile(r"Lantana\.Budget\.Core(\.(?!Ranks\b)[\w.]+)?|" + BUDGET_HEAPLANG)}
IMPORT = re.compile(r"^(public )?import ([\w.]+)[ \t]*$", re.M)
ANY = re.compile(r"^(?:public )?(?:meta )?import ([\w.]+)[ \t]*$", re.M)
PUB = re.compile(r"^public (?:meta )?import ([\w.]+)[ \t]*$", re.M)


def token(s, i):
    """The end of the argument token of `s` at `i` (an identifier or a parenthesized term)."""
    if i >= len(s):
        return None
    if s[i] == "(":
        depth = 0
        for j in range(i, len(s)):
            depth += {"(": 1, ")": -1}.get(s[j], 0)
            if depth == 0:
                m = re.match(r"(\.[A-Za-z_][\w']*)*", s[j + 1:])
                return j + 1 + m.end()
        return None
    m = re.match(r"[A-Za-z_][\w'.]*", s[i:])
    return i + m.end() if m else None


def reindex(s, cls, fields):
    out, pos = [], 0
    for m in re.finditer(r"(?<![\w.])%s (?=[A-Za-z_(])" % cls, s):
        if m.start() < pos:
            continue
        a = m.end()
        b = token(s, a)
        if b is None:
            continue
        w = s[a:b]
        if w in ("where", "with", "in", "Lv", "GS", "G") or w.endswith(".G") or w.endswith(".I"):
            continue
        out.append(s[pos:a] + " ".join(f"{w}.{x}" for x in fields))
        pos = b
    out.append(s[pos:])
    return "".join(out)


_pub = {}


def public_imports(mod):
    if mod not in _pub:
        base = ROOT / "no-step-index" if mod.startswith("NoStepIndex") else ROOT
        path = base / (mod.replace(".", "/") + ".lean")
        _pub[mod] = PUB.findall(path.read_text(encoding="utf-8")) if path.exists() else []
    return _pub[mod]


def reexports(mod, target, seen):
    if mod == target:
        return True
    if mod in seen:
        return False
    seen.add(mod)
    return any(reexports(m, target, seen) for m in public_imports(mod))


for f in sys.argv[1:]:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    for target, common in SIDES.items():
        imps = list(IMPORT.finditer(s))
        users = [m for m in imps if common.fullmatch(m.group(2))]
        if not users or any(m.group(2) == target for m in imps):
            continue
        last = users[-1]
        pub = last.group(1) or ""
        s = s[:last.end()] + f"\n{pub}import {target}" + s[last.end():]
    s = reindex(s, "HeapGS", ("I", "G"))
    s = reindex(s, "HeapStateGS", ("G",))
    p.write_text(s, encoding="utf-8")

# The added import is left out where another import already re-exports it.
_pub.clear()
for f in sys.argv[1:]:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    for target in SIDES:
        m = re.search(r"^(?:public )?import %s\n" % re.escape(target), s, re.M)
        if m and any(reexports(x, target, set()) for x in ANY.findall(s) if x != target):
            s = s[:m.start()] + s[m.end():]
    p.write_text(s, encoding="utf-8")
