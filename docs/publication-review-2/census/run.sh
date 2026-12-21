#!/usr/bin/env bash
# The reference census of `no-step-index/` (a review tool; it changes nothing in the repository).
# Usage: run.sh <repository root> <scratch directory> <output directory>
#   1. copies the package to the scratch directory and names its `example`s (name-examples.py),
#   2. builds the copy (the dependencies are read from the repository's .lake/packages),
#   3. runs Census.lean on it: census.tsv (one row per declaration) and edges.tsv (used, user, module),
#   4. derives path-closure.tsv (closure.py) and unreferenced.tsv (unused.py, cited.py).
set -euo pipefail
repo=$(realpath "$1"); scratch=$2; out=$(realpath "$3"); here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$scratch"; mkdir -p "$scratch/.lake" "$out"
ln -s "$repo/.lake/packages" "$scratch/.lake/packages"
rsync -a --exclude .git "$repo/no-step-index/" "$scratch/no-step-index/"
python3 "$here/name-examples.py" "$scratch/no-step-index"
cd "$scratch/no-step-index"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}"
lake build 2>&1 | grep -E 'error|Build completed|build failed' || true
CENSUS_OUT="$out" lake env lean "$here/Census.lean"
python3 "$here/closure.py" "$out" | tee "$out/path-closure.txt"
python3 "$here/unused.py" "$repo" "$out" "$scratch/no-step-index"
python3 "$here/cited.py" "$repo" "$out" | tee "$out/unreferenced.txt"
