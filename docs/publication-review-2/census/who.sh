#!/usr/bin/env bash
# usage: who.sh <declaration name without the NoStepIndex. prefix> -- every named declaration that mentions it
f=${CENSUS_OUT:-$(dirname "$0")/out}/edges.tsv
awk -F'\t' -v n="NoStepIndex.$1" '$1==n {u=$2; sub(/^NoStepIndex\./,"",u); m=$3; sub(/^NoStepIndex\./,"",m); printf "%-60s %s\n", u, m}' "$f" | sort -k2,2 -k1,1
