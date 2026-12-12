#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Split the declarations about ranks out of a Lean module of Lantana.

Usage: split_ranks.py FILE COMPANION [IMPORT...]

A top-level block of FILE (a declaration with its docstring and attributes, up to the next blank
line at column 0) that mentions the rank vocabulary (`HasRank`, `Fits`, `floor`, `RankEq`, ...)
is moved to COMPANION, which gets the same `namespace`/`section`/`variable`/`open`/`universe`
lines as FILE, in the same order, so that the moved declarations elaborate in the same context.
FILE keeps the other blocks. COMPANION gets the header of FILE (copyright, `module`), an import of
FILE's module and of the modules IMPORT, and the same `@[expose] public ... section`; its module docstring is a stub to be
written by hand. Headers `/-! ... Ranks -/` are dropped from FILE.

The conversion of FILE itself (its variables and types) is the business of `to_common.py`.
"""

import pathlib
import re
import sys

RANK = re.compile(r"\b(HasRank|Fits|floor\w*|RankEq|RankLe|FitsBelow|IPropAt|fits_\w+|"
                  r"not_fits_\w+|Rank\.\w+|GF\.I|repr|Stratified|Carrier)\b")
CONTEXT = re.compile(r"^(namespace |end\b|section\b|variable\b|open |universe |noncomputable section|"
                     r"@\[expose\]|public section|public noncomputable section)")
START = re.compile(r"^(instance|theorem|lemma|def|abbrev|class|structure|@\[|/--|set_option|omit|"
                   r"private|protected|noncomputable def|noncomputable instance|example|export|"
                   r"attribute|macro|syntax|notation|scoped|local)")


def module_of(path):
    parts = pathlib.Path(path).with_suffix("").parts
    i = parts.index("Lantana")
    return ".".join(parts[i:])


def blocks(lines):
    """Split into items: ('ctx', [line...]) for context, ('blk', [lines]) for a top-level
    block, ('raw', [line]) for anything else (blank lines, comments)."""
    out, i, n = [], 0, len(lines)
    while i < n:
        ln = lines[i]
        if CONTEXT.match(ln):
            j = i + 1
            if ln.startswith("variable"):
                while j < n and lines[j].startswith("  ") and lines[j].strip():
                    j += 1
            out.append(("ctx", lines[i:j]))
            i = j
        elif START.match(ln):
            j = i + 1
            while j < n and lines[j].strip() and not CONTEXT.match(lines[j]):
                prev = lines[j - 1].rstrip()
                if START.match(lines[j]) and not (prev.endswith("-/") or prev.startswith("@[")
                                                  or prev.endswith(" in")):
                    break
                j += 1
            out.append(("blk", lines[i:j]))
            i = j
        else:
            out.append(("raw", [ln]))
            i += 1
    return out


def main():
    src, comp = sys.argv[1], sys.argv[2]
    text = pathlib.Path(src).read_text(encoding="utf-8")
    lines = text.split("\n")
    # header: up to and including the `@[expose] ... section` line
    hi = next(i for i, l in enumerate(lines) if l.startswith("@[expose]"))
    header, body = lines[:hi + 1], lines[hi + 1:]
    keep, move = [], []
    for kind, ls in blocks(body):
        joined = "\n".join(ls)
        if kind == "ctx":
            keep += ls
            move += ls + [""]
        elif kind == "blk" and RANK.search(joined):
            move += ls + [""]
        elif kind == "raw" and re.match(r"^/-! #+ (Ranks|The ranks?)\b.*-/$", ls[0]):
            continue
        else:
            keep += ls
    pathlib.Path(src).write_text("\n".join(header + keep), encoding="utf-8")
    # the companion header
    mi = next(i for i, l in enumerate(lines) if l.strip() == "module")
    extra = [f"public import {m}" for m in sys.argv[3:]]
    comp_head = lines[:mi + 1] + ["", f"public import {module_of(src)}"] + extra + [
        "", "/-! # TODO -/", "", lines[hi], ""]
    pathlib.Path(comp).parent.mkdir(parents=True, exist_ok=True)
    pathlib.Path(comp).write_text("\n".join(comp_head + move), encoding="utf-8")


if __name__ == "__main__":
    main()
