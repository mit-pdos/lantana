#!/usr/bin/env bash
# Run from any directory. Keep the proofs out of the package's import graph.
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
cd "$study/../../no-step-index"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-8}
lake build --wfail
out=$(mktemp -d "$PWD/.lake/call-study.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
mkdir "$out/CallStudy"

# Use the package's enabled linters. The two implicit-variable options are also
# set in its lakefile. Treat every warning in the standalone files as an error.
mapfile -t flags < <(sed -nE 's/^([a-zA-Z.]+) = true$/-D\1=true/p' lakefile.toml)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
check() {
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    "${flags[@]}" -R "$study" "$@"
}
for module in Comparison Rules Factor Physical Contracts Direct Returns Separation Stored Limits \
    Tail Mixed Boundary Switch Paired Machine Boot Opaque Contrast \
    Exact Feedback Interaction Obstructions Exposure Probe Record Repack Roles Sites TwoSlots \
    Receiver Cover ReceiverLimits Active \
    Evidence Retain Frame Handoff Service Suspension Nesting Revival Selected Demand \
    Park ParkAdequacy ParkSwitch ParkMigrate HeapReturns \
    ParkCalls ParkHeap ParkKnown ParkKnot ParkPersist ParkPersistHeap \
    ParkContext ParkStore; do
  echo "Checking CallStudy.$module"
  check -o "$out/CallStudy/$module.olean" "$study/CallStudy/$module.lean"
done
check "$study/Audit.lean"
