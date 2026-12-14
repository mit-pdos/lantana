#!/usr/bin/env bash
# The surveys of the cleanup (docs/cleanup/), on a built tree of no-step-index/.
# Usage: docs/cleanup/tools/survey.sh OUTDIR
# Run no lake build in the tree at the same time.  Writes into OUTDIR:
#   graph.json           the import graph (graph.py)
#   usage.tsv            which declaration is used by how many others (Usage.lean)
#   unused-mentions.tsv  the declarations with no user, with their mentions in the sources
#                        (mentions.py)
# and prints the summary of mentions.py and of kept-set.py.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
tools=$(cd "$(dirname "$0")" && pwd)
pkg=$(cd "$tools/../../../no-step-index" && pwd)
python3 "$tools/graph.py" "$pkg" "$out/graph.json"
(cd "$pkg" && lake env lean --run "$tools/Usage.lean") > "$out/usage.tsv"
echo "usage.tsv: $(wc -l < "$out/usage.tsv") declarations"
python3 "$tools/mentions.py" "$pkg" "$out/usage.tsv" "$out/unused-mentions.tsv"
echo
python3 "$tools/kept-set.py" "$out/graph.json"
