#!/usr/bin/env bash
# usage: mod.sh <module suffix, e.g. Model.Logic.Own>  -- census rows of one module, compact
f=/home/agent/.claude-3/jobs/38cbe7d4/tmp/census/census.tsv
awk -F'\t' -v m="NoStepIndex.$1" 'NR==1{next} $2==m {n=$1; sub(/^NoStepIndex\./,"",n); printf "%4d %-9s %-5s u=%-4s same=%-3s path=%s pm=%s ext=%s lib=%s hl=%s sig=%s hllib=%s ex=%s tests=%s lim=%s  %s\n",$3,$4,$5,$6,$7,$8,$10,$11,$12,$13,$14,$15,$16,$17,$18,n}' "$f" | sort -n
