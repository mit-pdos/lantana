#!/usr/bin/env bash
# The repository's naming lint (docs/naming.md, scripts/naming/) on the package NoStepIndex,
# on a built tree of no-step-index/.
# Usage: docs/cleanup/tools/naming-lint.sh
# The lint is written for the root `Lantana`: the dump is made with a copy of
# scripts/naming/Dump.lean that also accepts the root `NoStepIndex`, and the root is renamed in
# the dump, so the findings print `Lantana.` for `NoStepIndex.` and `Lantana/` for
# `no-step-index/NoStepIndex/`.  Exit code: 0 if no finding, 1 otherwise.
set -euo pipefail
repo=$(cd "$(dirname "$0")/../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed 's/m.getRoot == `Lantana ||/m.getRoot == `Lantana || m.getRoot == `NoStepIndex ||/' \
  "$repo/scripts/naming/Dump.lean" > "$tmp/Dump.lean"
grep -q 'NoStepIndex' "$tmp/Dump.lean" || { echo "scripts/naming/Dump.lean changed: adapt this script"; exit 2; }
(cd "$repo/no-step-index" && lake env lean --run "$tmp/Dump.lean" NoStepIndex) \
  | awk -F'\t' '$3 ~ /^NoStepIndex/' | sed 's/NoStepIndex\./Lantana./g' > "$tmp/dump.tsv"
python3 "$repo/scripts/naming/lint.py" "$tmp/dump.tsv"
