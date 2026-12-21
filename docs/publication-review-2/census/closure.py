#!/usr/bin/env python3
"""Usage: closure.py <output directory of Census.lean>.
Which declarations of the critical path does the interface rest on, declaration by declaration?
Reads census.tsv (primary declarations) and edges.tsv (used, user, module of the user), takes the
transitive closure of `uses` from a set of roots, and counts the declarations of the path outside it.
Writes path-closure.tsv: one row per declaration of the path with the smallest root set that reaches it."""
import csv, collections, re, sys
def pretty(n):
    """The name as written: without the private prefix and the package's root namespace."""
    return re.sub(r'^_private\..*?\.0\.', '', n).removeprefix('NoStepIndex.')
D = sys.argv[1].rstrip('/') + '/'
rows = list(csv.DictReader(open(D + 'census.tsv'), delimiter='\t'))
mod = {r['name']: r['module'] for r in rows}
kind = {r['name']: r['kind'] for r in rows}
line = {r['name']: r['line'] for r in rows}
uses = collections.defaultdict(set)   # user -> used
for l in open(D + 'edges.tsv'):
    p = l.rstrip('\n').split('\t')
    if len(p) == 3:
        uses[p[1]].add(p[0])
def part(m):
    s = m.removeprefix('NoStepIndex.')
    for pre, name in [('Tests.', 'tests'), ('Examples.', 'examples'), ('Limits.', 'limits'), ('Extensions.', 'ext'),
                      ('ProofMode.', 'pm'), ('HeapLang.Lib.', 'hllib'), ('HeapLang.Sig.', 'sig'), ('HeapLang', 'hl'),
                      ('Lib.', 'lib'), ('Prelude.', 'prelude')]:
        if s.startswith(pre): return name
    if s.startswith('Model.') or s.startswith('ProgramLogic.') or s == 'IProp': return 'path'
    return 'root'
def closure(roots):
    seen = set(roots); stack = list(roots)
    while stack:
        n = stack.pop()
        for u in uses.get(n, ()):
            if u not in seen:
                seen.add(u); stack.append(u)
    return seen
names = list(mod)
P = {n: part(mod[n]) for n in names}
stages = [('sig', {'sig'}), ('+hl,hllib,pm', {'sig', 'hl', 'hllib', 'pm'}), ('+examples', {'sig', 'hl', 'hllib', 'pm', 'examples'}),
          ('+lib,ext', {'sig', 'hl', 'hllib', 'pm', 'examples', 'lib', 'ext'}),
          ('+limits', {'sig', 'hl', 'hllib', 'pm', 'examples', 'lib', 'ext', 'limits'}),
          ('+tests', {'sig', 'hl', 'hllib', 'pm', 'examples', 'lib', 'ext', 'limits', 'tests'})]
reach = {}
for label, ps in stages:
    c = closure([n for n in names if P[n] in ps])
    for n in c:
        reach.setdefault(n, label)
path = [n for n in names if P[n] == 'path']
def synt(n):
    return '«' in n or n.split('.')[-1].startswith(('term', 'tactic', 'unexpand', 'delab', 'command')) or '_aux' in n
tot = collections.Counter(); byk = collections.defaultdict(collections.Counter)
out = [['name', 'module', 'line', 'kind', 'first_reached_from']]
for n in sorted(path, key=lambda n: (mod[n], int(line[n] or 0))):
    if synt(n): continue
    r = reach.get(n, 'never')
    tot[r] += 1; byk[kind[n]][r] += 1
    out.append([pretty(n), mod[n].removeprefix('NoStepIndex.'), line[n], kind[n], r])
csv.writer(open(D + 'path-closure.tsv', 'w'), delimiter='\t', lineterminator='\n').writerows(out)
order = [s[0] for s in stages] + ['never']
print('declarations of the critical path (syntax declarations excluded):', sum(tot.values()))
print('first reached from: ' + ', '.join(f'{k}={tot[k]}' for k in order))
for k in sorted(byk):
    print(f'  {k:10s} ' + ', '.join(f'{o}={byk[k][o]}' for o in order))
# per directory
perdir = collections.defaultdict(collections.Counter)
for row in out[1:]:
    d = '/'.join(row[1].split('.')[:2])
    perdir[d][row[4]] += 1
print()
for d in sorted(perdir):
    c = perdir[d]; n = sum(c.values())
    print(f'  {d:28s} {n:4d}: ' + ', '.join(f'{o}={c[o]}' for o in order))
