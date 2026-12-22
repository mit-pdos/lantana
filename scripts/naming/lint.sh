#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The naming lint (docs/naming.md): dumps the declarations of Lantana and of the LantanaTest
# modules (scripts/naming/Dump.lean, on the built tree) and checks them (scripts/naming/lint.py).
# Usage: scripts/naming/lint.sh   (on a built tree)
# Exit code: 0 if no violation, 1 otherwise.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean --run scripts/naming/Dump.lean Lantana | awk -F'\t' '$3 ~ /^Lantana/' > "$tmp/lantana.tsv"
# The test modules in one import: no two of them declare the same name.
mods=$(find LantanaTest -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g')
# shellcheck disable=SC2086
lake env lean --run scripts/naming/Dump.lean $mods | awk -F'\t' '$3 ~ /^LantanaTest/' > "$tmp/test.tsv"
python3 scripts/naming/lint.py --tree "$tmp/lantana.tsv" "$tmp/test.tsv"
