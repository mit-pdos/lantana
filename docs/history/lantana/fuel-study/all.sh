#!/usr/bin/env bash
# Run from the repository root after `lake build`:  docs/history/lantana/fuel-study/all.sh
# Prints the timings quoted in docs/history/lantana/fuel-modularity.md and checks the three prototypes.
# About ten minutes on one core.
set -u
. docs/history/lantana/fuel-study/env.sh
S=docs/history/lantana/fuel-study
B=$S/build

echo "== A client proof with K more specs in its context (CPU seconds, import included)"
for mode in unfolded sealed named namedall opaque iris irisnamed; do
  for k in 0 50 100; do
    python3 $S/gen_client.py $k $mode > /dev/null
    python3 $S/run.py $B/client_${mode}_${k}.lean
  done
done
python3 $S/gen_client.py 0 const > /dev/null
python3 $S/run.py $B/client_const_0.lean
python3 $S/gen_client.py 200 unfolded > /dev/null
python3 $S/run.py $B/client_unfolded_200.lean 1

echo "== Twenty calls of one tactic under K specs (CPU seconds, import included)"
for tac in base omega simp simp_at decide assumption trivial subst cases bv_omega bv_decide \
    simp_all grind; do
  for mode in unfolded named struct; do
    for k in 0 100; do
      python3 $S/gen_tactic.py $tac $k $mode > /dev/null
      python3 $S/run.py $B/tactic_${tac}_${mode}_${k}.lean 1
    done
  done
done

echo "== Prototypes (no output means it compiles)"
for f in Classes ClassClient ClassLock; do
  echo "-- $f"
  "$LEAN" -o $B/$f.olean $S/proto/$f.lean 2>&1 | cut -c1-160 | head -3
done
echo "-- Inferred (expected: istart does not support creating mvars)"
"$LEAN" $S/proto/Inferred.lean 2>&1 | cut -c1-160 | head -3
echo "-- the axioms the prototypes depend on"
"$LEAN" $S/proto/Axioms.lean 2>&1 | cut -c1-160
