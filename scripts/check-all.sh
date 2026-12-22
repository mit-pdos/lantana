#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The checks of the code of the repository, in order; stops at the first one that fails. The
# port of Lantana to the interface of the package NoStepIndex is complete: there is no tree old/.
#   1. the build of the three libraries, with warnings as errors;
#   2. no sorry, admit, axiom, native_decide, disabled kernel check or unlimited heartbeats
#      (scripts/audit.sh);
#   3. the layering of the library and of the tests, with the two rules that bind Lantana to
#      the package, and the root modules that list every file (scripts/check-imports.sh);
#   4. the tests (`lake test`);
#   5. the closed statements are those of the base scripts/statements/
#      (scripts/check-statements.sh);
#   6. no axiom beyond propext, Classical.choice and Quot.sound, and the main theorems of
#      scripts/Axioms.lean are those of the section "Main theorems" of README.md
#      (scripts/Axioms.lean);
#   7. the naming conventions of docs/naming.md (scripts/naming/lint.sh);
#   8. with `--package`, the package's own checks (no-step-index/scripts/check-all.sh).
# Off here: the file map docs/review-guide.md (scripts/check-guide.py) and the citations of the
# documents and the comments (scripts/check-citations.py), which the lanes of the documents check.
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
step "statements" scripts/check-statements.sh
step "axioms" lake env lean --run scripts/Axioms.lean
step "naming" scripts/naming/lint.sh
if [ $package -eq 1 ]; then step "package" no-step-index/scripts/check-all.sh; fi
echo "all checks passed"
