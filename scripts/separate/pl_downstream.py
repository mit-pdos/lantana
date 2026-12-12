#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Adapt a module stated over the tower to the separated program logic (the mechanical part).

Usage: pl_downstream.py FILE...

  * a module that imports a common module of the program logic also imports its tower side
    `Lantana.ProgramLogic.Ranks`;
  * the classes of the program logic are reindexed (`pl_reindex.py --tower`): `HistGS … W.G`,
    `TemporalGS … W.I W.G`, `StateInterp … (IProp W)`, `LantanaGS … W.I (IProp W)`,
    `lwp.Hyp Expr Val (IProp W)`;
  * a universe level of the meta code is `Lean.Level` (`Level` is the order of levels of
    `Lantana.Prelude.Level`).

The import of `Lantana.ProgramLogic.Ranks` is then left out where another import already
re-exports it (see `prune` below, run after all files are rewritten).
"""

import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
IMPORT = re.compile(r"^(public )?import (Lantana\.ProgramLogic(?:\.[\w.]+)?)[ \t]*$", re.M)

files = sys.argv[1:]
subprocess.run([sys.executable, str(HERE / "pl_reindex.py"), "--tower", *files], check=True)
for f in files:
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    imps = list(IMPORT.finditer(s))
    common = [m for m in imps if ".Ranks" not in m.group(2) and m.group(2) != "Lantana.ProgramLogic"]
    has_ranks = any(m.group(2) in ("Lantana.ProgramLogic", "Lantana.ProgramLogic.Ranks")
                    for m in imps)
    if common and not has_ranks:
        last = common[-1]
        pub = last.group(1) or ""
        s = s[:last.end()] + f"\n{pub}import Lantana.ProgramLogic.Ranks" + s[last.end():]
    s = re.sub(r"\{u : Level\}", "{u : Lean.Level}", s)
    p.write_text(s, encoding="utf-8")


ROOT = HERE.parent.parent
TARGET = "Lantana.ProgramLogic.Ranks"
ANY = re.compile(r"^(?:public )?(?:meta )?import ([\w.]+)[ \t]*$", re.M)
PUB = re.compile(r"^public (?:meta )?import ([\w.]+)[ \t]*$", re.M)
_pub = {}


def public_imports(mod):
    if mod not in _pub:
        base = ROOT / "no-step-index" if mod.startswith("NoStepIndex") else ROOT
        path = base / (mod.replace(".", "/") + ".lean")
        _pub[mod] = PUB.findall(path.read_text(encoding="utf-8")) if path.exists() else []
    return _pub[mod]


def reexports(mod, seen=None):
    """`mod` is `TARGET` or re-exports it through public imports."""
    seen = set() if seen is None else seen
    if mod == TARGET:
        return True
    if mod in seen:
        return False
    seen.add(mod)
    return any(reexports(m, seen) for m in public_imports(mod))


def prune(f):
    p = pathlib.Path(f)
    s = p.read_text(encoding="utf-8")
    m = re.search(r"^(?:public )?import Lantana\.ProgramLogic\.Ranks\n", s, re.M)
    if m and any(reexports(x) for x in ANY.findall(s) if x != TARGET):
        p.write_text(s[:m.start()] + s[m.end():], encoding="utf-8")


for f in files:
    prune(f)
