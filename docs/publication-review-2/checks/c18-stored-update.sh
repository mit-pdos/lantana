#!/usr/bin/env bash
# Check C18 of the review (T2, E13): `Tests/Model/Foundations/StoredUpdate.lean`, the demonstration
# of the combination of the two foundations, compiles with its section "It can be stored"
# (`fits_update`, by `fits_known`, and the instance it feeds) and `fits_updateAt` removed, and
# without the import of `Model/Combined/KnownFits` (the cut, which that import brought, is imported
# directly). Usage, from `no-step-index/`: ../docs/publication-review-2/checks/c18-stored-update.sh
# Expected: "exit 0". Writes one temporary file and removes it.
set -euo pipefail
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 - "$tmp/StoredUpdateNoFits.lean" <<'PY'
import sys
src = open('NoStepIndex/Tests/Model/Foundations/StoredUpdate.lean').read()
out = src.replace('public import NoStepIndex.Model.Combined.KnownFits\n',
                  'public import NoStepIndex.Model.Knowledge.Cut\n')
assert out != src
a = out.index('/-! ## 1. It can be stored -/'); b = out.index('/-! ## Cells -/'); out = out[:a] + out[b:]
a = out.index('theorem fits_updateAt'); b = out.index('theorem cell_runAt'); out = out[:a] + out[b:]
assert 'fits_known' not in out and 'Stratified' not in out
open(sys.argv[1], 'w').write(out)
print(f'removed {len(src.splitlines()) - len(out.splitlines())} of {len(src.splitlines())} lines')
PY
lake env lean "$tmp/StoredUpdateNoFits.lean" && echo "exit 0"
