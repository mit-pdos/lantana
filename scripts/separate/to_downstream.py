#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Adapt a module stated over the tower to the separated base logic (the mechanical part).

Usage: to_downstream.py FILE...

  * the imports of `Lantana.BaseLogic.IProp` and `Lantana.BaseLogic.ClosedWorld` become imports
    of their places under `Lantana.BaseLogic.Ranks`, and a module that imports a common module of
    the base logic also imports the tower side `Lantana.BaseLogic.Ranks`;
  * a class of the base logic indexed by a ghost signature is applied to `W.G` instead of the
    world signature `W` (`ModelGS Idx GF` becomes `ModelGS Idx GF.G`);
  * `fupd_soundness_emp W` becomes `fupd_soundness_emp (IProp W)`.
"""

import pathlib
import re
import sys

# Class name, number of arguments before the signature.
CLASSES = {"GhostMapPG": 0, "InvHeapGpreS": 2, "InvHeapGS": 2, "MonoListPG": 0, "LockLevelG": 0,
           "ModelGpreS": 1, "ModelGS": 1, "OSatGpreS": 0, "OSatGS": 0, "MHistGS": 0,
           "MHistGpreS": 0, "OWitGpreS": 0, "OWitGS": 0, "OFairGpreS": 1, "OFairGS": 1,
           "OForestGpreS": 0, "OForestGS": 0, "CInvG": 0}
CLASS_RE = re.compile(r"(?<![\w.])(%s)(?![\w.])" % "|".join(CLASSES))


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


def reindex(s):
    out, pos = [], 0
    for m in CLASS_RE.finditer(s):
        if m.start() < pos:
            continue
        i = m.end()
        ok = True
        for _ in range(CLASSES[m.group(1)] + 1):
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
        arg = s[a:b]
        if arg.endswith(".G") or arg in ("G", "where", "with", "in"):
            continue
        out.append(s[pos:b] + ".G")
        pos = b
    out.append(s[pos:])
    return "".join(out)


IMPORT = re.compile(r"^(public )?import (Lantana\.BaseLogic(?:\.[\w.]+)?)\s*$", re.M)

for f in sys.argv[1:]:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    s = s.replace("import Lantana.BaseLogic.IProp\n", "import Lantana.BaseLogic.Ranks.IProp\n")
    s = s.replace("import Lantana.BaseLogic.ClosedWorld\n",
                  "import Lantana.BaseLogic.Ranks.ClosedWorld\n")
    imps = list(IMPORT.finditer(s))
    common = [m for m in imps if ".Ranks" not in m.group(2) and m.group(2) != "Lantana.BaseLogic"]
    has_ranks = any(m.group(2) in ("Lantana.BaseLogic", "Lantana.BaseLogic.Ranks") for m in imps)
    if common and not has_ranks:
        last = common[-1]
        pub = last.group(1) or ""
        s = s[:last.end()] + f"\n{pub}import Lantana.BaseLogic.Ranks" + s[last.end():]
    s = reindex(s)
    s = re.sub(r"\bfupd_soundness_emp (\w+)\b(?! :=)", r"fupd_soundness_emp (IProp \1)", s)
    p.write_text(s, encoding="utf-8")
