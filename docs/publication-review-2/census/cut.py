#!/usr/bin/env python3
"""Usage: cut.py <output directory of Census.lean> <regex>.
Which declarations of the critical path does the user's side (HeapLang/Sig, HeapLang, HeapLang/Lib, ProofMode,
Examples) reach only through declarations whose name matches the regex?  (Closure with those nodes removed.)"""
import csv, collections, re, sys
D = sys.argv[1].rstrip('/') + '/'; pat = re.compile(sys.argv[2])
rows = list(csv.DictReader(open(D + 'census.tsv'), delimiter='\t'))
mod = {r['name']: r['module'] for r in rows}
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
def closure(roots, banned=lambda n: False):
    seen = set(r for r in roots if not banned(r)); stack = list(seen)
    while stack:
        n = stack.pop()
        for u in uses.get(n, ()):
            if u not in seen and not banned(u):
                seen.add(u); stack.append(u)
    return seen
user_side = [n for n in mod if part(mod[n]) in ('sig', 'hl', 'hllib', 'pm', 'examples')]
full = closure(user_side)
cut = closure(user_side, lambda n: bool(pat.search(n)))
path = lambda s: sorted(n for n in s if n in mod and part(mod[n]) == 'path')
lost = [n for n in path(full) if n not in cut]
print(f'path declarations reached from the user side: {len(path(full))}; without the nodes matching /{sys.argv[2]}/: {len(path(cut))}; only through them: {len(lost)}')
by = collections.defaultdict(list)
for n in lost: by[mod[n].removeprefix('NoStepIndex.')].append(re.sub(r'^_private\..*?\.0\.', '', n).removeprefix('NoStepIndex.'))
for m in sorted(by): print(f'  {m}: ' + ' '.join(by[m]))
