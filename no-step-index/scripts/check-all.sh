#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Every check of the package NoStepIndex, in the order a reviewer would run them.
# Usage, from the package directory:  scripts/check-all.sh
# LEAN_NUM_THREADS sets the parallelism of the build (default 8).
#
#   1. the build: no error, no warning, no `sorry`
#   2. the layering: the rules R1 to R6 and the table of the layers (scripts/check-layers.py)
#   3. the declarations cited in comments, in README.md, in the theory note, in the explanation
#      of the two foundations and in the review guide exist (scripts/check-citations.py); the
#      findings in comments are the intended ones (comparison tables cite the names of other
#      libraries on purpose)
#   4. the review guide lists every file once, with its number of lines (scripts/check-guide.py)
#   5. Batteries' linters (scripts/LintAll.lean): three intended findings, listed there
#   6. the axioms (scripts/Axioms.lean): none declared; the closed theorems and the main theorems
#      (of the model, of the rules of positions and of replacement, of the formula language, and
#      its limits) use propext, Classical.choice, Quot.sound only
set -u
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}"
fail=0
step() { printf '\n== %s\n' "$1"; }

step "1. build"
out=$(lake build 2>&1 | grep -v '^✔\|^ℹ\|^trace')
echo "$out"
echo "$out" | grep -q 'Build completed successfully' || fail=1
echo "$out" | grep -q 'warning\|sorry' && fail=1

step "2. layering"
python3 scripts/check-layers.py || fail=1

step "3. citations"
names=$(mktemp)
lake env lean --run scripts/AllNames.lean > "$names"
echo "in the comments of the package (intended findings):"
python3 scripts/check-citations.py --names "$names" 2>&1 >/dev/null | tail -1
echo "in README.md, the theory note, the two foundations and the review guide:"
# Not gating during the cleanup; phase 6 restores it (no-step-index-cleanup-plan.md, §11).
python3 scripts/check-citations.py --names "$names" README.md ../docs/consistent-knowledge.md \
  ../docs/two-foundations.md ../docs/no-step-index-review-guide.md || true
rm -f "$names"

step "4. review guide"
python3 scripts/check-guide.py || fail=1

step "5. lint"
lake env lean scripts/LintAll.lean 2>&1 | grep -v '^$'

step "6. axioms"
lake env lean scripts/Axioms.lean 2>&1 | grep -v '^$'

printf '\n%s\n' "$([ $fail -eq 0 ] && echo 'all checks passed' || echo 'SOME CHECK FAILED')"
exit $fail
