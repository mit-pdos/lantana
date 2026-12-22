#!/usr/bin/env bash
# The reference census of `no-step-index/` (a review tool; it changes nothing in the repository).
# Usage: run.sh <repository root> <scratch directory> <output directory>
#   1. copies the package to the scratch directory and names its `example`s as definitions
#      (name-examples.py), builds the copy (the dependencies are read from the repository's
#      .lake/packages) and lists the examples that are propositions (PropExamples.lean);
#   2. names the examples again from the pristine sources, the propositions as theorems
#      (a definition's proofs are deduplicated by Lean, a theorem is stored as written; see
#      name-examples.py), and rebuilds: only the files with examples change;
#        keep-def.txt       propositions whose proof uses a section variable that the statement
#                           does not mention: they elaborate as definitions only;
#        guarded-skip.txt   examples under #guard_msgs whose pinned messages change under a name;
#                           the other examples under #guard_msgs are named too;
#   3. runs Census.lean on it: census.tsv (one row per declaration) and edges.tsv (used, user, module),
#      and PropExamples.lean again for shared-aux.tsv (what the deduplication still hides);
#   4. adds the uses of `rfl` theorems by `simp`, which leave no reference in a proof term
#      (RflTheorems.lean, rfl-edges.py: rfl-edges.tsv);
#   5. derives path-closure (closure.py), client-closure (clients.py), unreferenced (unused.py, cited.py).
set -euo pipefail
repo=$(realpath "$1"); scratch=$2; out=$(realpath "$3"); here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$scratch"; mkdir -p "$scratch/.lake" "$out"
ln -s "$repo/.lake/packages" "$scratch/.lake/packages"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}"
build() { (cd "$scratch/no-step-index" && lake build 2>&1 | grep -E 'error|Build completed|build failed' || true); }
rsync -a --exclude .git --exclude .lake "$repo/no-step-index/" "$scratch/no-step-index/"
python3 "$here/name-examples.py" "$scratch/no-step-index"
build
(cd "$scratch/no-step-index" && CENSUS_OUT="$out" lake env lean "$here/PropExamples.lean")
rsync -a --exclude .git --exclude .lake "$repo/no-step-index/" "$scratch/no-step-index/"
python3 "$here/name-examples.py" "$scratch/no-step-index" --props "$out/prop-examples.txt" \
  --keep-def "$here/keep-def.txt" --guarded ALL --skip "$here/guarded-skip.txt"
build
cd "$scratch/no-step-index"
CENSUS_OUT="$out" lake env lean "$here/Census.lean"
CENSUS_OUT="$out" lake env lean "$here/PropExamples.lean"
CENSUS_OUT="$out" lake env lean "$here/RflTheorems.lean"
python3 "$here/rfl-edges.py" "$out" "$scratch/no-step-index"
python3 "$here/closure.py" "$out" | tee "$out/path-closure.txt"
python3 "$here/clients.py" "$out" | tee "$out/client-closure.txt"
python3 "$here/unused.py" "$repo" "$out" "$scratch/no-step-index"
python3 "$here/cited.py" "$repo" "$out" | tee "$out/unreferenced.txt"
