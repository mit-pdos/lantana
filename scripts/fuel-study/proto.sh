#!/usr/bin/env bash
# Run from the repository root after `lake build`:  scripts/fuel-study/proto.sh Budget BudgetFlag
# Compiles proto/<Name>.lean into build/<Name>.olean, in the order given.  No output after a
# name means the file compiles.
set -u
. scripts/fuel-study/env.sh
for f in "$@"; do
  echo "-- $f"
  "$LEAN" -o "$FUEL_STUDY/build/$f.olean" "$FUEL_STUDY/proto/$f.lean" 2>&1 | cut -c1-600 | head -80
done
