# Source this from the repository root after `lake build`:  . docs/history/lantana/fuel-study/env.sh
# It points `lean` at the built library and at the two helper modules of this directory.
export FUEL_STUDY="$PWD/docs/history/lantana/fuel-study"
export LEAN="$(lake env printenv LEAN_SYSROOT)/bin/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH):$FUEL_STUDY/build"
mkdir -p "$FUEL_STUDY/build"
[ -f "$FUEL_STUDY/build/Seal.olean" ] ||
  "$LEAN" -o "$FUEL_STUDY/build/Seal.olean" "$FUEL_STUDY/Seal.lean"
[ -f "$FUEL_STUDY/build/Sealed.olean" ] ||
  "$LEAN" -o "$FUEL_STUDY/build/Sealed.olean" "$FUEL_STUDY/Sealed.lean"
