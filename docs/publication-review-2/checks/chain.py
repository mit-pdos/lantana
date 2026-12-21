#!/usr/bin/env python3
"""Brute force over all maps V on the powerset of an n-element set (as bitmasks): compare
  known V  = meet of the class generated from the top by V and meets, with
  chain V  = meet of the class generated from the top by y |-> y /\\ V y and meets (the deflationary iteration)."""
import itertools, sys
def run(n, limit=None):
    N = 1 << n; top = N - 1
    strict = 0; total = 0; first = None; bigger_wrong = 0
    for V in itertools.product(range(N), repeat=N):
        total += 1
        gen = {top}
        changed = True
        while changed:
            changed = False
            for y in list(gen):
                for z in (V[y],) + tuple(y & w for w in gen):
                    if z not in gen:
                        gen.add(z); changed = True
        known = top
        for y in gen: known &= y
        d = top
        while True:
            e = d & V[d]
            if e == d: break
            d = e
        assert known & d == known            # known <= chain limit, always
        assert d & V[d] == d                 # the chain limit is consistent
        assert known & V[known] == known     # known is consistent
        if known != d:
            strict += 1
            if first is None: first = (V, known, d, sorted(gen))
        if limit and total >= limit: break
    return total, strict, first
for n in (1, 2):
    total, strict, first = run(n)
    print(f'n={n}: maps {total}, known < chain limit in {strict}')
    if first:
        V, known, d, gen = first
        fmt = lambda s: '{' + ','.join('abc'[i] for i in range(n) if s >> i & 1) + '}'
        print('  first example: V = ' + ', '.join(f'{fmt(y)}->{fmt(V[y])}' for y in range(1 << n)))
        print(f'  generated class = {[fmt(g) for g in gen]}, known = {fmt(known)}, chain limit = {fmt(d)}')
