#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The checks of the repository while Lantana is ported to the interface of the package
# NoStepIndex, in order; stops at the first one that fails. The tree before the port is under
# old/ and is not built; a layer leaves old/ when it is ported.
#   1. the build of the three libraries, with warnings as errors;
#   2. no sorry, admit, axiom, native_decide or disabled kernel check (scripts/audit.sh);
#   3. the layering, with the two rules that bind Lantana to the package
#      (scripts/check-imports.sh);
#   4. the tests (`lake test`);
#   5. with `--package`, the package's own checks (no-step-index/scripts/check-all.sh).
# Off until the port is done, with their scripts kept: the axioms and the main theorems
# (scripts/Axioms.lean), the naming conventions (scripts/naming/lint.sh), the file map
# (scripts/check-guide.py) and the citations (scripts/check-citations.py).
# Usage: scripts/check-all.sh [--package] [threads]   (default: LEAN_NUM_THREADS, else 8)
set -euo pipefail
cd "$(dirname "$0")/.."
package=0
if [ "${1:-}" = "--package" ]; then package=1; shift; fi
export LEAN_NUM_THREADS="${1:-${LEAN_NUM_THREADS:-8}}"
step() { echo "== $1"; shift; "$@"; }
step "build" lake build --wfail Lantana NoStepIndex LantanaTest
step "audit" scripts/audit.sh
step "layering" scripts/check-imports.sh
step "tests" lake test
if [ $package -eq 1 ]; then step "package" no-step-index/scripts/check-all.sh; fi
echo "all checks passed"
