#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The repository's naming lint (../docs/naming.md: ../scripts/naming/Dump.lean and lint.py) on the
# package NoStepIndex, on a built tree, with the findings that stay in scripts/naming-allow.txt,
# and a check that no declaration name contains a part of scripts/naming-dropped.txt.
# Usage, from the package directory: scripts/naming-lint.sh
#
# The lint is written for the root `Lantana`: the dump is made with a copy of Dump.lean that also
# accepts the root `NoStepIndex`, the root is written `Lantana` for the lint, and `NoStepIndex`
# again in its findings. The script prints the findings that no entry of the allow-list matches,
# the entries that match no finding and the names that contain a dropped part, then a summary.
# Exit status: 0 if there are none, 1 otherwise, 2 if the repository's lint changed and this
# script must be adapted.
set -euo pipefail
cd "$(dirname "$0")/.."
repo=..
allow=scripts/naming-allow.txt
dropped=scripts/naming-dropped.txt
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed 's/m.getRoot == `Lantana ||/m.getRoot == `Lantana || m.getRoot == `NoStepIndex ||/' \
  "$repo/scripts/naming/Dump.lean" > "$tmp/Dump.lean"
grep -q 'NoStepIndex' "$tmp/Dump.lean" \
  || { echo "scripts/naming/Dump.lean changed: adapt $0"; exit 2; }
lake env lean --run "$tmp/Dump.lean" NoStepIndex | awk -F'\t' '$3 ~ /^NoStepIndex/' \
  | sed 's/NoStepIndex\./Lantana./g' > "$tmp/dump.tsv"
python3 "$repo/scripts/naming/lint.py" "$tmp/dump.tsv" 2> "$tmp/summary.txt" \
  | sed 's/Lantana\./NoStepIndex./g; s#^Lantana/#NoStepIndex/#' > "$tmp/findings.txt" || true
python3 - "$allow" "$tmp/findings.txt" "$tmp/summary.txt" "$dropped" "$tmp/dump.tsv" <<'EOF'
import re
import sys

allow, findings, summary, dropped, dump = sys.argv[1:]
entries, bad, reason = [], 0, False
for n, line in enumerate(open(allow, encoding="utf-8"), 1):
    line = line.rstrip("\n")
    if line.startswith("#"):
        reason = True
    elif not line.strip():
        reason = False
    else:
        if not reason:
            print(f"{allow}:{n}: an entry with no comment above it: {line}")
            bad += 1
        pattern = ".*".join(re.escape(p) for p in line.split("*"))
        entries.append((n, line, re.compile(pattern + r"\Z")))
lines = [ln.rstrip("\n") for ln in open(findings, encoding="utf-8") if ln.strip()]
used, allowed = set(), 0
for ln in lines:
    hits = [n for n, _, r in entries if r.match(ln.split(": ", 1)[1])]
    used.update(hits)
    if hits:
        allowed += 1
    else:
        print(ln)
        bad += 1
for n, line, _ in entries:
    if n not in used:
        print(f"{allow}:{n}: an entry that matches no finding: {line}")
        bad += 1
names = [ln.split("\t")[0].replace("Lantana.", "NoStepIndex.", 1)
         for ln in open(dump, encoding="utf-8") if ln.strip()]
parts = [ln.rstrip("\n").split(": ", 1) for ln in open(dropped, encoding="utf-8")
         if ln.strip() and not ln.startswith("#")]
named = 0
for part, word in parts:
    start = "" if part[0] == "_" or part[0].isupper() else r"(?:^|(?<=[._]))"
    pattern = re.compile(start + re.escape(part) + r"(?![a-z])")
    for name in names:
        if pattern.search(name):
            print(f"{name}: contains the dropped part `{part}` (write {word})")
            named += 1
bad += named
decls = open(summary, encoding="utf-8").read().split(" in ")[-1].strip()
print(f"naming: {len(lines)} findings in {decls}, {allowed} of them in the allow-list; "
      f"{named} names with a dropped part; {bad} problems")
sys.exit(1 if bad else 0)
EOF
