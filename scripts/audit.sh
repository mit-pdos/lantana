#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Audit the Lean sources of the library (Lantana), its tests (LantanaTest) and the package
# NoStepIndex (no-step-index/NoStepIndex): no sorry, admit, axiom or native_decide, no disabled
# kernel check and no unlimited heartbeats. The axioms that the theorems depend on are checked by
# scripts/check-all.sh.
# Usage: scripts/audit.sh [dir]   (default: the repository root)
set -euo pipefail
root=${1:-$(dirname "$0")/..}
# The tactic `admit`, not the English word in a comment: at the start of a line or after `by`,
# `;`, `(`, `·` or `<;>`.
admit='(^|\bby|[;(·>])\s*admit\b'
pat='\bsorry\b|'"$admit"'|^\s*axiom\b|\bnative_decide\b'
pat+='|set_option\s+debug\.skipKernelTC|set_option\s+maxHeartbeats\s+0\b'
hits=$(grep -rnE --include='*.lean' --exclude-dir=.lake "$pat" "$root/Lantana" \
  "$root/Lantana.lean" "$root/LantanaTest" "$root/LantanaTest.lean" \
  "$root/no-step-index/NoStepIndex" "$root/no-step-index/NoStepIndex.lean" || true)
if [ -n "$hits" ]; then
  echo "$hits"
  echo "audit: forbidden construct found (see above)"
  exit 1
fi
echo "audit: ok"
