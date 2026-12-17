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
#   8. the main theorems of scripts/Axioms.lean are those of the section "Main theorems" of
#      README.md;
#   9. the naming conventions of docs/naming.md (scripts/naming/lint.sh);
#  10. the file map docs/review-guide.md lists every Lean file once (scripts/check-guide.py);
#  11. the paths, names and sections that README.md, the documents and the comments cite exist
#      (scripts/check-citations.py).
# Usage: scripts/check-all.sh [threads]   (default: LEAN_NUM_THREADS, else 8)
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${1:-${LEAN_NUM_THREADS:-8}}"
step() { echo "== $1"; shift; "$@"; }
# The names of the list `mainTheorems` of scripts/Axioms.lean, relative to
# `Lantana.HeapLang.Examples` for the case studies and to `Lantana` for the others, against the
# first name of each item of the section "Main theorems" of README.md.
main_theorems() {
  local readme listed
  readme=$(sed -n '/^## Main theorems/,/^## /p' README.md | sed -n 's/^- `\([^`]*\)`.*/\1/p' \
    | sort)
  listed=$(sed -n '/^def mainTheorems/,/]$/p' scripts/Axioms.lean \
    | grep -o '`Lantana\.[A-Za-z0-9_.]*' \
    | sed -e 's/^`Lantana\.HeapLang\.Examples\.//' -e 's/^`Lantana\.//' | sort)
  if [ -n "$readme" ] && [ "$readme" = "$listed" ]; then
    echo "the main theorems of scripts/Axioms.lean are those of README.md: $(echo "$listed" | wc -l)"
  else
    echo "the main theorems of scripts/Axioms.lean (<) and of README.md (>) differ:"
    diff <(echo "$listed") <(echo "$readme") || true
    return 1
  fi
}
step "build" lake build --wfail Lantana NoStepIndex LantanaTest
step "audit" scripts/audit.sh
step "layering" scripts/check-imports.sh
step "foundations" python3 scripts/check-foundations.py --strict
step "surface" python3 scripts/check-surface.py
step "package axioms" lake env lean no-step-index/scripts/Axioms.lean
step "axioms" lake env lean --run scripts/Axioms.lean
step "main theorems" main_theorems
step "naming" scripts/naming/lint.sh
step "guide" python3 scripts/check-guide.py
step "citations" python3 scripts/check-citations.py
echo "all checks passed"
