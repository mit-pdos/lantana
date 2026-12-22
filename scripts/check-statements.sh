#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The statement base: the closed statements of Lantana do not drift unseen. It dumps the
# statement of every closed theorem (scripts/Statements.lean, on the built tree) and compares each
# with its file in scripts/statements/, the base. It fails on a statement that changed (and shows
# the difference) or that disappeared, and lists the closed theorems that the base does not have.
# With --update it rewrites the base from the dump.
#
# A changed closed statement is a deliberate act: the commit that changes it runs
# `scripts/check-statements.sh --update` and carries the change of the base, so that a reviewer
# reads the old and the new statement side by side in the diff of scripts/statements/. A new
# closed theorem enters the base the same way. What a statement reaches (the definitions it
# unfolds to) is not compared: `lake env lean --run scripts/Statements.lean DIR` writes it to
# DIR/reaches/.
# Usage: scripts/check-statements.sh [--update]   (on a built tree)
set -euo pipefail
cd "$(dirname "$0")/.."
base=scripts/statements
update=0
if [ "${1:-}" = "--update" ]; then update=1; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean --run scripts/Statements.lean "$tmp/dump"
if [ $update -eq 1 ]; then
  rm -rf "$base"
  mkdir -p "$base"
  cp "$tmp"/dump/*.txt "$base"/
  echo "check-statements: the base has $(find "$base" -name '*.txt' | wc -l) statements"
  exit 0
fi
status=0
for f in "$base"/*.txt; do
  n=$(basename "$f" .txt)
  if [ ! -e "$tmp/dump/$n.txt" ]; then
    echo "check-statements: $n: disappeared"; status=1
  elif ! cmp -s "$f" "$tmp/dump/$n.txt"; then
    echo "check-statements: $n: changed"
    diff -u "$f" "$tmp/dump/$n.txt" || true
    status=1
  fi
done
new=0
for f in "$tmp"/dump/*.txt; do
  n=$(basename "$f" .txt)
  if [ ! -e "$base/$n.txt" ]; then
    echo "check-statements: $n: new, not in the base"; new=$((new + 1))
  fi
done
if [ $status = 0 ]; then
  echo "check-statements: ok ($(find "$base" -name '*.txt' | wc -l) statements as in the base," \
    "$new new)"
fi
exit $status
