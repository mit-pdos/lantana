#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Every check of the repository, in order; stops at the first one that fails.
#   1. the build of the three libraries, with warnings as errors;
#   2. no sorry, admit, axiom, native_decide or disabled kernel check (scripts/audit.sh);
#   3. the layering of the library (scripts/check-imports.sh);
#   4. the two foundations, by directory (scripts/check-foundations.py);
#   5. the surface of a development at one world (scripts/check-surface.py);
#   6. the axioms of the package's theorems (no-step-index/scripts/Axioms.lean);
#   7. the axioms of every declaration of Lantana and LantanaTest (scripts/Axioms.lean);
#   8. the naming conventions of docs/naming.md (scripts/naming/lint.sh).
# Usage: scripts/check-all.sh [threads]   (default: LEAN_NUM_THREADS, else 8)
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${1:-${LEAN_NUM_THREADS:-8}}"
step() { echo "== $1"; shift; "$@"; }
step "build" lake build --wfail Lantana NoStepIndex LantanaTest
step "audit" scripts/audit.sh
step "layering" scripts/check-imports.sh
step "foundations" python3 scripts/check-foundations.py --strict
step "surface" python3 scripts/check-surface.py
step "package axioms" lake env lean no-step-index/scripts/Axioms.lean
step "axioms" lake env lean --run scripts/Axioms.lean
step "naming" scripts/naming/lint.sh
echo "all checks passed"
