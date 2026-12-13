#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Turn a named proposition type in a statement into an ascription.

`f (PROP := IProp W) a b ⊢ …` becomes `(f a b : IProp W) ⊢ …` for the functions in PROP_FUNS,
whose value is a proposition, on the lines given as FILE:LINE (the output of
scripts/check-surface.py, rule (b)).  Other lines are printed for a hand edit.

Usage: scripts/check-surface.py | scripts/separate/ascribe.py
"""

import re
import sys

PROP_FUNS = {
    "threadExpr", "Par.le", "Budget.paid", "Obl.fuel", "Wit.layer", "stateInterp",
    "HeapLang.stateInterp", "Fair.count", "Fair.wit", "regEntryInterp", "LantanaGS.forkPost",
    "Budget.gas", "lapFuels", "threadMapAuth", "CancelableInvariant.own",
}

NAMED = re.compile(r"\(PROP := IProp (?P<w>[\w']+|\([^()]*\))\) ")
ATOM_START = re.compile(r"[\w.#&@‹∅'⟨\[({?]")
OPEN, CLOSE = "([{⟨", ")]}⟩"


def group_end(s, i):
    depth = 0
    while i < len(s):
        if s[i] in OPEN:
            depth += 1
        elif s[i] in CLOSE:
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return None


def args_end(s, i):
    """The end of the arguments of an application that start at `i` on the line `s`."""
    end = i
    while True:
        j = end
        while j < len(s) and s[j] == " ":
            j += 1
        if j >= len(s) or not ATOM_START.match(s[j]):
            return end
        if s[j] in OPEN:
            k = group_end(s, j)
        else:
            k = j
            while k < len(s) and (s[k].isalnum() or s[k] in "_.#&'₀₁₂₃₄₅₆₇₈₉∅?"):
                k += 1
            if k < len(s) and s[k] == "(":
                k = group_end(s, k)
        if k is None or k == j:
            return end
        end = k


def head_start(s, i):
    """The start of the function applied before position `i`, and its name; named arguments
    before `(PROP := …)` are kept with it."""
    j = i
    while True:
        k = j
        while k > 0 and s[k - 1] == " ":
            k -= 1
        if k > 0 and s[k - 1] == ")":
            depth, m = 0, k - 1
            while m >= 0:
                if s[m] == ")":
                    depth += 1
                elif s[m] == "(":
                    depth -= 1
                    if depth == 0:
                        break
                m -= 1
            if re.match(r"\(\w+ := ", s[m:k]):
                j = m
                continue
        m = k
        while m > 0 and (s[m - 1].isalnum() or s[m - 1] in "_.'"):
            m -= 1
        return m, s[m:k]


def ascribe(line):
    m = NAMED.search(line)
    if not m:
        return None
    start, name = head_start(line, m.start())
    if name not in PROP_FUNS:
        return None
    end = args_end(line, m.end() - 1)
    head = line[start:m.start()].rstrip()
    rest = line[m.end():end]
    return line[:start] + "(" + head + " " + rest + " : IProp " + m.group("w") + ")" + line[end:]


def main():
    todo = {}
    for row in sys.stdin:
        mm = re.match(r"(\S+?):(\d+): \(b\) named index `\(PROP := IProp", row)
        if mm:
            todo.setdefault(mm.group(1), []).append(int(mm.group(2)))
    for path, lines in todo.items():
        with open(path, encoding="utf-8") as f:
            text = f.read().split("\n")
        for n in lines:
            new = ascribe(text[n - 1])
            if new is None:
                print(f"by hand: {path}:{n}: {text[n - 1].strip()}")
            else:
                text[n - 1] = new
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(text))


if __name__ == "__main__":
    main()
