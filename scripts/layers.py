# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""The layers of the library as `scripts/check-imports.sh` states them, for the other scripts.

`order()` is the list of the layers, then of the two languages, then of the trees above them,
from the arrays `layers`, `languages` and `tops` of that script; `part_of(modules)` gives the
layer or language of each module name, by its function `comp_of` (so `Lantana.Budget.HeapLang.…`
belongs to `HeapLang`, the entry `Lantana.Budget` to `Budget`, the modules `Lantana.Examples.…`
to `Examples`, and the modules of `no-step-index/` to `NoStepIndex`). `critical_path()` is the
list of the layers of Lantana on the critical path, the first ones up to `critical_last`, which
import no later layer and of the package only what that script allows.
"""
import pathlib
import re
import subprocess

SCRIPT = pathlib.Path(__file__).resolve().parent / "check-imports.sh"


def _source():
    return SCRIPT.read_text(encoding="utf-8")


def order():
    text = _source()
    return [w for k in ("layers", "languages", "tops")
            for w in re.search(rf"^{k}=\(([^)]*)\)", text, re.M).group(1).split()]


def critical_path():
    text = _source()
    layers = re.search(r"^layers=\(([^)]*)\)", text, re.M).group(1).split()
    last = re.search(r"^critical_last=(\S+)", text, re.M).group(1)
    return [w for w in layers[:layers.index(last) + 1] if w != "NoStepIndex"]


def part_of(modules):
    comp_of = re.search(r"^comp_of\(\) \{.*?^\}", _source(), re.M | re.S).group(0)
    out = subprocess.run(["bash", "-c", comp_of + '\nwhile read -r m; do comp_of "$m"; done'],
                         input="".join(m + "\n" for m in modules), capture_output=True,
                         text=True, check=True).stdout.split("\n")
    return dict(zip(modules, out))
