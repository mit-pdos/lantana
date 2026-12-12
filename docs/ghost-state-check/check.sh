#!/bin/bash
# Compiles the files of this directory over the package `no-step-index/` of the branch
# `agent/no-step-index-theory` at commit a847521, in the order of `order.txt`.
#
# Usage: check.sh <copy of no-step-index/ at a847521> <output directory>
#
# A module marked `new` in `order.txt` is taken from this directory, and a module marked
# `unchanged` from the copy of the package. Run the script from a tree whose `lake env` gives
# the Iris package, for instance the root of this repository.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
SNAP=$1
OUT=$2
mkdir -p "$OUT/NoStepIndex"
BASE=$(lake env printenv LEAN_PATH)
export LEAN_PATH=$OUT:$BASE
while read -r m kind; do
  if [ "$kind" = new ]; then root=$HERE; else root=$SNAP; fi
  echo "compiling $m ($kind)"
  mkdir -p "$(dirname "$OUT/NoStepIndex/$m.olean")"
  lean --root="$root" -o "$OUT/NoStepIndex/$m.olean" "$root/NoStepIndex/$m.lean"
done < "$HERE/order.txt"
echo "check: ok"
