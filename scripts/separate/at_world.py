#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Restate the classes of a user's file at one world.

The library's classes have forms at a world (`Lantana.World`, exported beside the common
classes): `HeapGS GF` for `HeapGS GF.I GF.G`, `ModelGS Idx GF` for `ModelGS Idx GF.G`,
`StateInterp Expr State Event GF` for `StateInterp Expr State Event (IProp GF)`, and so on.  This
script rewrites the common forms applied at the indices of a world `W` (a name or a parenthesized
term) into the forms at `W`, and the safety adequacy theorems called with `(PROP := IProp W)`
into their forms at a world called with `(GF := W)`.

Usage: scripts/separate/at_world.py FILE...
"""

import re
import sys

W = r"(?P<w>[A-Za-z_][\w']*|\([^()]*\))"
TOK = r"(?:[\w.'₀-₉]+|\([^()]*\))"


def wref(name="w"):
    return r"(?P=" + name + r")"


# Classes over a ghost signature only, with the world in the place of the signature: the
# arguments before it, as a count.
G_ONLY = {
    "HeapStateGS": 0, "HeapStateGpreS": 0, "OSatGS": 0, "OSatGpreS": 0, "OWitGS": 0,
    "OWitGpreS": 0, "OForestGS": 0, "OForestGpreS": 0, "MHistGS": 0, "MHistGpreS": 0,
    "CInvG": 0, "LockLevelG": 0, "MonoNatG": 0, "MonoZG": 0, "ToyGS": 0, "ToyGpreS": 0,
    "GhostMapG": 0, "GhostMapPG": 0, "GhostVarG": 0, "MonoListG": 0, "MonoListPG": 0,
    "CrashRegistryG": 0, "ModelGS": 1, "ModelGpreS": 1, "OFairGS": 1, "OFairGpreS": 1,
    "HistGS": 3, "genHeapGS": 2, "genHeapPreS": 2, "InvHeapGS": 2, "InvHeapGpreS": 2,
}

# Classes over a level type and a ghost signature (`… W.I W.G`).
I_G = {"HeapGS": 0, "TemporalGS": 3, "RegGS": 3, "RegGpreS": 3, "TemporalGpreS": 4}

# Classes and structures over a proposition type (`… (IProp W)`).
PROP_ONLY = {
    "StateInterp": 3, "TemporalInterp": 3, "TemporalRegister": 3, "EraLabels": 0,
    "lwp.Hyp": 2, "lwp.Iface": 2, "lwp.CallSpec": 2, "Spec": 3,
}


def args(n):
    return "".join(r"(?:" + TOK + r"\s+)" for _ in range(n))


RULES = []
for c, n in G_ONLY.items():
    RULES.append((re.compile(r"(?<![\w.])(?P<head>(?:[\w]+\.)*" + re.escape(c) + r"\s+"
                             + args(n) + r")" + W + r"\.G\b"),
                  lambda m: m.group("head") + m.group("w")))
for c, n in I_G.items():
    RULES.append((re.compile(r"(?<![\w.])(?P<head>(?:[\w]+\.)*" + re.escape(c) + r"\s+"
                             + args(n) + r")" + W + r"\.I\s+" + wref() + r"\.G\b"),
                  lambda m: m.group("head") + m.group("w")))
RULES.append((re.compile(r"(?<![\w.])(?P<head>LantanaGS\s+" + args(4) + r")" + W
                         + r"\.I\s+\(IProp\s+" + wref() + r"\)"),
              lambda m: m.group("head") + m.group("w")))
for c, n in PROP_ONLY.items():
    RULES.append((re.compile(r"(?<![\w.])(?P<head>(?:[\w]+\.)*" + re.escape(c) + r"\s+"
                             + args(n) + r")\(IProp\s+" + W + r"\)"),
                  lambda m: m.group("head") + m.group("w")))
# The cameras of a world: `Lantana.Ghost.ElemG W.G A` is `ElemG W A`.
RULES.append((re.compile(r"(?<![\w.])(?:Lantana\.)?Ghost\.ElemG\s+" + W + r"\.G\b"),
              lambda m: "ElemG " + m.group("w")))
# A ghost signature named in a proof: the propositions determine it.
RULES.append((re.compile(r"\(PROP := IProp\s+" + W + r"\)\s+\(G := " + wref() + r"\.G\)"),
              lambda m: "(PROP := IProp " + m.group("w") + ")"))
RULES.append((re.compile(r"(?P<head>(?<![\w.])(?![\w.]*ofNames\b)[\w.]+\s+)\(G := " + W + r"\.G\)"),
              lambda m: m.group("head") + "(PROP := IProp " + m.group("w") + ")"))
# The safety adequacy theorems at a world.
RULES.append((re.compile(r"\b(?P<head>lwp_adequacy_safety(?:_si_late)?)\s+\(PROP := IProp\s+"
                         + W + r"\)"),
              lambda m: m.group("head") + " (GF := " + m.group("w") + ")"))


def rewrite(text):
    for rule, sub in RULES:
        while True:
            new = rule.sub(sub, text)
            if new == text:
                break
            text = new
    return text


def main(paths):
    for p in paths:
        with open(p, encoding="utf-8") as f:
            old = f.read()
        new = rewrite(old)
        if new != old:
            with open(p, "w", encoding="utf-8") as f:
                f.write(new)
            print("rewrote", p)


if __name__ == "__main__":
    main(sys.argv[1:])
