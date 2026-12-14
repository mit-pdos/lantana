#!/usr/bin/env python3
"""Textual cross-check of the declarations that the survey of uses reports as used by nothing.

    python3 mentions.py <repo>/no-step-index USAGE.tsv OUT.tsv

Counts the mentions of the last component of each such name in the Lean sources, comments
stripped, outside the declaration itself.  No mention: unused, instances and `simp` lemmas
aside.  Some mentions: to check (dot notation and `example` blocks).  OUT.tsv has, per name:
name, kind, module, line, endLine, simp, private, and the mentions in the theory, in the
examples and in its own module.  The table printed is per directory."""
import csv, os, re, sys, collections
root, usage, outfile = sys.argv[1], sys.argv[2], sys.argv[3]
def strip_comments(s):
    out = []; i = 0; n = len(s); depth = 0
    while i < n:
        if s.startswith('/-', i): depth += 1; i += 2; continue
        if depth and s.startswith('-/', i): depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if s[i] == '\n' else ' '); i += 1; continue
        if s.startswith('--', i):
            while i < n and s[i] != '\n': i += 1
            continue
        out.append(s[i]); i += 1
    return ''.join(out)
tok = re.compile(r"[A-Za-z_α-ωΑ-Ω][\w'!?α-ωΑ-Ω₀-₉]*(?:\.[A-Za-z_][\w'!?₀-₉]*)*")
files = {}
for d, _, fs in os.walk(os.path.join(root, 'NoStepIndex')):
    for f in fs:
        if f.endswith('.lean'):
            p = os.path.join(d, f); m = os.path.relpath(p, root)[:-5].replace('/', '.')
            files[m] = strip_comments(open(p, encoding='utf-8').read()).split('\n')
# index: last component -> list of (module, line)
idx = collections.defaultdict(list)
for m, lines in files.items():
    for ln, line in enumerate(lines, 1):
        for t in tok.findall(line):
            for comp in set(t.split('.')):
                idx[comp].append((m, ln))
rows = list(csv.reader(open(usage), delimiter='\t'))
out = []
for r in rows:
    name, kind, mod, l1, l2, th, ex, own, simp, priv, ums = r
    if not (th == '0' and ex == '0' and own == '0') or not l1.isdigit(): continue
    last = name.split('.')[-1]
    a, b = int(l1), int(l2)
    mth = mex = mown = 0
    for (m, ln) in idx.get(last, ()):
        if m == mod and a <= ln <= b: continue
        if m == mod: mown += 1
        elif '.Examples.' in m: mex += 1
        else: mth += 1
    out.append((name, kind, mod, l1, l2, simp, priv, mth, mex, mown))
w = csv.writer(open(outfile, 'w'), delimiter='\t')
for o in out: w.writerow(o)
def d(m):
    p = m.split('.')[1:]
    if p[0] == 'Examples': return 'Examples/' + p[1]
    return '/'.join(p[:2]) if len(p) > 2 else p[0]
S = collections.defaultdict(collections.Counter)
for name, kind, mod, l1, l2, simp, priv, mth, mex, mown in out:
    c = S[d(mod)]; c['n'] += 1
    k = 'inst' if kind == 'instance' else ('thm' if kind == 'theorem' else 'def')
    if mth + mex + mown == 0: c['zero'] += 1; c['zero_' + k] += 1; c['zero_lines'] += int(l2) - int(l1) + 1
    else: c['some'] += 1
print(f"{'directory':26} unused | no mention anywhere (thm/def/inst, lines) | mentioned somewhere")
T = collections.Counter()
for k in sorted(S, key=lambda k: (k.startswith('Examples'), k)):
    c = S[k]
    print(f"{k:26} {c['n']:5}  | {c['zero']:4} ({c['zero_thm']}/{c['zero_def']}/{c['zero_inst']}, {c['zero_lines']:5}) | {c['some']:4}")
    if not k.startswith('Examples'): T.update(c)
print('theory:', T['n'], 'unused;', T['zero'], 'with no mention (', T['zero_thm'], 'thm', T['zero_def'], 'def', T['zero_inst'], 'inst;', T['zero_lines'], 'lines);', T['some'], 'mentioned')
