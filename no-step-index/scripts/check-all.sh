#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Every check of the package NoStepIndex, in the order a reviewer would run them. Each step can
# fail; the script runs them all, names the steps that failed, and exits with 1 if any did.
# Usage, from the package directory:  scripts/check-all.sh
# LEAN_NUM_THREADS sets the parallelism of the build (default 8).
#
#   1. the build (`lake build`): it completes, with no warning (a `sorry` is one, and so is a
#      finding of the linters that lakefile.toml switches on, those of Iris-Lean)
#   2. the layering (scripts/check-layers.py): the rules R1 to R9, of which R8 asks that every
#      file be a module of one form, with its module docstring and no line over 100 characters,
#      and R9 that every file of the critical path (Model/, ProgramLogic/, IProp.lean) be one the
#      interface rests on; it prints the table of the layers, which closes the path
#   3. the citations (scripts/check-citations.py): every declaration, every module and every path
#      cited in a comment of the package, in README.md, in ../docs/two-foundations.md, in
#      ../docs/no-step-index-usage.md, in ../docs/consistent-knowledge.md, in
#      ../docs/no-step-index-review-guide.md and in ../docs/total-correctness-calls.md exists
#   4. the review guide (scripts/check-guide.py): it lists every file once, the files of the
#      critical path in its section and no other there, a file after the files it imports, with
#      its number of lines and what it is for in at most two sentences
#   5. Batteries' linters (scripts/LintAll.lean): exactly the findings listed there
#   6. the axioms (scripts/Axioms.lean): none is declared, no declaration uses `sorry`, and no
#      declaration of the package depends on an axiom other than propext, Classical.choice and
#      Quot.sound;
#      the main theorems of scripts/Axioms.lean are those of the section "Main theorems" of
#      README.md
#   7. the naming lint (scripts/naming-lint.sh): exactly the findings of scripts/naming-allow.txt,
#      and no declaration name that contains a part of scripts/naming-dropped.txt
#   8. the design of total correctness against a call specification: its proofs,
#      ../docs/total-correctness-calls/TotalCalls.lean, a file outside the library, elaborate
#      against the built package with no error and no warning, and the theorems whose axioms it
#      prints depend on no axiom other than propext, Classical.choice and Quot.sound
#   9. the statement of the closing theorems (scripts/StatementBase.lean): the definitions of
#      the package that the statements of the interface's adequacy theorems unfold to are on the
#      critical path, or of the signature, the heap or HeapLang's state; and the counts that the
#      review guide gives for the first of them are those that the program prints
set -u
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}"
failed=()
step() { printf '\n== %s\n' "$1"; }
fail() { failed+=("$1"); }

step "1. build"
out=$(lake build 2>&1)
status=$?
echo "$out" | grep -v '^✔\|^ℹ\|^trace'
if [ $status -ne 0 ] || ! echo "$out" | grep -q 'Build completed successfully' \
    || echo "$out" | grep -q 'warning\|sorry'; then
  fail 1
fi

step "2. layering"
python3 scripts/check-layers.py || fail 2

step "3. citations"
names=$(mktemp)
lake env lean --run scripts/AllNames.lean > "$names" || fail 3
echo "in the comments of the package:"
python3 scripts/check-citations.py --names "$names" || fail 3
echo "in README.md and the five documents:"
python3 scripts/check-citations.py --names "$names" README.md ../docs/two-foundations.md \
  ../docs/no-step-index-usage.md ../docs/consistent-knowledge.md \
  ../docs/no-step-index-review-guide.md ../docs/total-correctness-calls.md || fail 3
rm -f "$names"

step "4. review guide"
python3 scripts/check-guide.py || fail 4

step "5. lint"
out=$(lake env lean scripts/LintAll.lean 2>&1) || fail 5
echo "$out" | grep -v '^$'

step "6. axioms"
out=$(lake env lean scripts/Axioms.lean 2>&1) || fail 6
echo "$out" | grep -v '^$'
readme=$(sed -n '/^## Main theorems/,/^## /p' README.md | grep -o '`[^`/ ]*`' | tr -d '`' \
  | grep -v '\.lean$' | sort)
listed=$(grep -o '``NoStepIndex\.[^], ]*' scripts/Axioms.lean | sed 's/^``NoStepIndex\.//' | sort)
if [ -n "$readme" ] && [ "$readme" = "$listed" ]; then
  echo "the main theorems of scripts/Axioms.lean are those of README.md: $(echo "$listed" | wc -l)"
else
  echo "the main theorems of scripts/Axioms.lean (<) and of README.md (>) differ:"
  diff <(echo "$listed") <(echo "$readme")
  fail 6
fi

step "7. naming"
scripts/naming-lint.sh || fail 7

step "8. total correctness against calls"
out=$(lake env lean ../docs/total-correctness-calls/TotalCalls.lean 2>&1)
status=$?
echo "$out" | grep -v '^$'
others=$(echo "$out" | sed -n 's/.* depends on axioms: \[\(.*\)\]$/\1/p' | tr ',' '\n' \
  | tr -d ' ' | grep -vx 'propext\|Classical\.choice\|Quot\.sound')
if [ $status -ne 0 ] || echo "$out" | grep -q ': error\|: warning' || [ -n "$others" ]; then
  fail 8
fi

step "9. the statement of the closing theorems"
out=$(lake env lean scripts/StatementBase.lean 2>&1) || fail 9
echo "$out" | grep -v '^    \|^$'
counts=$(echo "$out" | sed -n '1s/^.*: stated with //p')
if [ -z "$counts" ] || ! tr '\n' ' ' < ../docs/no-step-index-review-guide.md | tr -s ' ' \
    | grep -qF "$counts"; then
  echo "the review guide does not give the counts: $counts"
  fail 9
fi

if [ ${#failed[@]} -eq 0 ]; then
  printf '\nall checks passed\n'
else
  printf '\nFAILED: step %s\n' "$(echo "${failed[@]}" | tr ' ' '\n' | uniq | paste -sd, -)"
  exit 1
fi
