#!/usr/bin/env bash
# Run from the repository root after `lake build`:  scripts/fuel-study/budget.sh
# Compiles the `Budget` prototypes of docs/fuel-clocks.md and prints the axioms they depend on.
# No output after a name means the file compiles.  About fifteen seconds.
# `scripts/fuel-study/proto.sh SizeBench` prints what one evaluation of a size costs.
set -u
bash scripts/fuel-study/proto.sh Budget BudgetFlag BudgetLoop BudgetObl BudgetMach BudgetTree BudgetApply GasFail
. scripts/fuel-study/env.sh
echo "-- the axioms the prototypes depend on"
"$LEAN" "$FUEL_STUDY/proto/BudgetAxioms.lean" 2>&1 | cut -c1-200
echo "-- sorry or axiom in the prototype sources (none expected)"
grep -n "sorry\|^axiom" "$FUEL_STUDY"/proto/Budget*.lean "$FUEL_STUDY"/proto/GasFail.lean || echo "none"
