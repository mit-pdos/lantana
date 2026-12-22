#!/usr/bin/env bash
# Check C27 of the review (E22): `Tests/ProgramLogic/Formula/World.lean`, the world that seven tests
# and three limits are stated in, assembled by the library's sums (`Signature.single`, `⊕ₛ`,
# `Algebras.sum`) where the file gives the slots, the memberships and the installations by hand.
# The file elaborates so, with `Handles level` found by instance search and its three closing
# examples unchanged.
# Usage, from `no-step-index/`: ../docs/publication-review-2/checks/c27-world-by-sums.sh
# Expected: "exit 0". Writes one temporary file and removes it.
#
# Not run by this script, done once in a copy of the package (2026-12-22): with the file replaced
# by the one written here, `Formula/{Ambient, NativeLeaves, Link, CellList, Positions, Decorator,
# ImportReader}` and `Limits/ProgramLogic/{PlainNotKnown, PlainNotKnownTask, NoSameRankImport}`
# build unchanged; `Formula/MixedWorld.lean`, which takes the `Bool` slots of this world, does not
# and wants the same rewrite (`MixedLink` and `Integration` import it).
set -euo pipefail
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 - "$tmp/WorldSums.lean" <<'PY'
import sys
src = open('NoStepIndex/Tests/ProgramLogic/Formula/World.lean').read()
s = src
def cut(s, a, b, new):
    i = s.index(a); j = s.index(b); return s[:i] + new + s[j:]
def rep(s, old, new):
    assert old in s, old
    return s.replace(old, new, 1)
s = rep(s, 'public import NoStepIndex.HeapLang.Adequacy\n',
        'public import NoStepIndex.HeapLang.Adequacy\npublic import NoStepIndex.Model.Formula.Sum\n'
        'public import NoStepIndex.Model.Formula.Single\n')
s = cut(s, '/-- The node fragments of the world', '/-- The ask signature of the world',
        '/-- The node signature of the world. -/\nabbrev nodes : Signature.{1} :=\n'
        '  Signature.single handles ⊕ₛ Signature.single (connectives El)\n\n')
s = rep(s, 'instance : FragmentIn handles nodes := ⟨false, rfl⟩\n\n'
           'instance : FragmentIn (connectives El) nodes := ⟨true, rfl⟩\n\n', '')
s = cut(s, '/-- The algebras of the rank `r`', '/-- The level: the ground level',
        '/-- The algebras of the rank `r`: the handles and the connectives. -/\n'
        'abbrev algebrasAt (r : Ordinal.{0}) : Algebras nodes asks Base GF r nodes :=\n'
        '  (Algebras.single handlesAlgebra).sum (.single (connectivesAlgebra El))\n\n')
s = rep(s, 'instance : Handles level := ⟨rfl⟩\n\ninstance : Connectives level El := ⟨⟨rfl⟩⟩\n',
        'example : Handles level := inferInstance\n\ninstance : Connectives level El := ⟨inferInstance⟩\n')
assert 'nodeParts' not in s and '⟨false, rfl⟩' not in s
open(sys.argv[1], 'w').write(s)
print(f'{len(src.splitlines())} lines by hand, {len(s.splitlines())} by sums')
PY
lake env lean "$tmp/WorldSums.lean" && echo "exit 0"
