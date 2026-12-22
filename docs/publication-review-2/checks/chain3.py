#!/usr/bin/env python3
"""n = 3, random sample of maps V on the powerset of {a,b,c}: is `known V` ever strictly below the limit
of the deflationary iteration d := d /\\ V d from the top?"""
import random
n = 3; N = 1 << n; top = N - 1
random.seed(1)
fmt = lambda s: '{' + ','.join('abc'[i] for i in range(n) if s >> i & 1) + '}'
strict = 0; first = None; T = 200000
for t in range(T):
    V = [random.randrange(N) for _ in range(N)]
    gen = {top}; changed = True
    while changed:
        changed = False
        for y in list(gen):
            for z in [V[y]] + [y & w for w in gen]:
                if z not in gen:
                    gen.add(z); changed = True
    known = top
    for y in gen: known &= y
    d = top
    while d & V[d] != d: d &= V[d]
    assert known & d == known
    if known != d:
        strict += 1
        if first is None or len(gen) < len(first[3]): first = (V, known, d, sorted(gen))
print(f'sampled {T} maps: known < chain limit in {strict}')
if first:
    V, known, d, gen = first
    print('  smallest example found: V = ' + ', '.join(f'{fmt(y)}->{fmt(V[y])}' for y in range(N)))
    print(f'  generated class = {[fmt(g) for g in gen]}; known = {fmt(known)}; chain limit = {fmt(d)}')
