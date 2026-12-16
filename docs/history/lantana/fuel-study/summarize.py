#!/usr/bin/env python3
"""summarize.py LOG -- from the output of all.sh, print the client-proof times and, for each
tactic, the time that 100 specs add to one call (milliseconds), by the form of the specs."""
import re, sys
log = open(sys.argv[1]).read()
t = {}
for m in re.finditer(r'^(\w+)\.lean: cpu=([0-9.]+)s errors=(\d+)', log, re.M):
    t[m.group(1)] = (float(m.group(2)), int(m.group(3)))

print('client proof, CPU seconds (! = errors)')
for mode in ['unfolded', 'sealed', 'named', 'namedall', 'opaque', 'iris', 'irisnamed', 'const']:
    cells = []
    for k in [0, 50, 100, 200]:
        v = t.get(f'client_{mode}_{k}')
        if v:
            cells.append(f'K={k}: {v[0]:.2f}' + ('!' if v[1] else ''))
    print(f'  {mode:10s} ' + '  '.join(cells))

print('time added to one call by 100 specs, ms (! = the K=100 file has errors)')
tacs = ['omega', 'simp', 'simp_at', 'decide', 'assumption', 'trivial', 'subst', 'cases',
        'bv_omega', 'bv_decide', 'simp_all', 'grind']
for tac in tacs:
    cells = []
    for mode in ['unfolded', 'named', 'struct']:
        b0, b1 = t[f'tactic_base_{mode}_0'][0], t[f'tactic_base_{mode}_100'][0]
        x0, x1 = t[f'tactic_{tac}_{mode}_0'], t[f'tactic_{tac}_{mode}_100']
        add = ((x1[0] - x0[0]) - (b1 - b0)) / 20 * 1000
        cells.append(f'{mode} {add:7.1f}' + ('!' if x1[1] else ' '))
    print(f'  {tac:10s} ' + '  '.join(cells))
