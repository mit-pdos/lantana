#!/usr/bin/env bash
# Compile the check of the redesign over a copy of the package NoStepIndex.
#
# Usage, from the root of this repository (so that `lake env` gives the Iris package):
#   docs/ghost-state-check/check.sh <copy of no-step-index/> <output directory> [jobs]
#
# It makes the overlay in <output directory>/overlay: the files that the port script produces
# from the package (tools/port.py), then the files of NoStepIndex/ here on top of them. It
# compiles the modules of modules.txt from the overlay over the package into
# <output directory>/olean, and prints `check: ok`. A second run compiles only what changed.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pkg=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
jobs=${3:-3}
mkdir -p "$out/overlay"
python3 "$here/tools/port.py" "$pkg" "$out/overlay" --libraries --examples
rsync -rc "$here/NoStepIndex/" "$out/overlay/NoStepIndex/"
# shellcheck disable=SC2046
python3 "$here/tools/build.py" "$out/overlay" "$pkg" "$out/olean" -j "$jobs" \
  --drop "$here/drop.txt" $(cat "$here/modules.txt") | grep -v '^ok '
echo "check: ok"
