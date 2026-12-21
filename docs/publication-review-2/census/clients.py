#!/usr/bin/env python3
"""Usage: clients.py <output directory of Census.lean>.
What do the clients of the package rest on?  Roots: the declarations of Examples/ and HeapLang/Lib/ (the case studies
and the libraries written at the interface).  For every part of the package: how many of its declarations are in the
closure of the roots.  Writes client-closure.tsv (name, module, kind, reached: yes/no) for the parts below the roots."""
import csv, collections, re, sys
D = sys.argv[1].rstrip('/') + '/'
rows = list(csv.DictReader(open(D + 'census.tsv'), delimiter='\t'))
mod = {r['name']: r['module'] for r in rows}; kind = {r['name']: r['kind'] for r in rows}; line = {r['name']: r['line'] for r in rows}
uses = collections.defaultdict(set)
for l in open(D + 'edges.tsv'):
    p = l.rstrip('\n').split('\t')
    if len(p) == 3: uses[p[1]].add(p[0])
def part(m):
    s = m.removeprefix('NoStepIndex.')
    for pre, name in [('Tests.', 'tests'), ('Examples.', 'examples'), ('Limits.', 'limits'), ('Extensions.', 'ext'),
                      ('ProofMode.', 'pm'), ('HeapLang.Lib.', 'hllib'), ('HeapLang.Sig.', 'sig'), ('HeapLang', 'hl'),
                      ('Lib.', 'lib'), ('Prelude.', 'prelude')]:
        if s.startswith(pre): return name
    if s.startswith('Model.') or s.startswith('ProgramLogic.') or s == 'IProp': return 'path'
    return 'root'
def synt(n):
    return '«' in n or n.split('.')[-1].startswith(('term', 'tactic', 'unexpand', 'delab', 'command')) or '_aux' in n \
        or bool(re.search(r'(^|\.)ex_[A-Za-z0-9]+_L\d+$', n))
def closure(roots):
    seen = set(roots); stack = list(roots)
    while stack:
        n = stack.pop()
        for u in uses.get(n, ()):
            if u not in seen: seen.add(u); stack.append(u)
    return seen
roots = [n for n in mod if part(mod[n]) in ('examples', 'hllib')]
c = closure(roots)
tot = collections.Counter(); hit = collections.Counter()
out = [['name', 'module', 'line', 'kind', 'reached_from_clients']]
pretty = lambda n: re.sub(r'^_private\..*?\.0\.', '', n).removeprefix('NoStepIndex.')
for n in sorted(mod, key=lambda n: (mod[n], int(line[n] or 0))):
    p = part(mod[n])
    if synt(n) or p in ('tests', 'limits', 'examples', 'hllib', 'root'): continue
    d = mod[n].removeprefix('NoStepIndex.').split('.')
    key = p if p != 'path' else '/'.join(d[:2])
    tot[key] += 1; hit[key] += n in c
    out.append([pretty(n), mod[n].removeprefix('NoStepIndex.'), line[n], kind[n], 'yes' if n in c else 'no'])
csv.writer(open(D + 'client-closure.tsv', 'w'), delimiter='\t', lineterminator='\n').writerows(out)
print('declarations in the closure of Examples/ and HeapLang/Lib/ (syntax declarations excluded):')
for k in sorted(tot): print(f'  {k:26s} {hit[k]:4d} of {tot[k]:4d}  ({100*hit[k]//tot[k]}%)')
P = [k for k in tot if '/' in k or k == 'IProp']
print(f'  critical path in all       {sum(hit[k] for k in tot if k.startswith(("Model", "ProgramLogic", "IProp")))} of {sum(tot[k] for k in tot if k.startswith(("Model", "ProgramLogic", "IProp")))}')
