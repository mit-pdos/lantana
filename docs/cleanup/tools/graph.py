#!/usr/bin/env python3
"""Import graph of the package NoStepIndex.

    python3 graph.py <repo>/no-step-index OUT.json

Per module (`NoStepIndex.<path with dots>`): `lines`, `imports` and `importers` (direct), `deps`
and `users` (transitive), and the number of users in the theory and in the examples."""
import os, re, sys, json, collections
root = sys.argv[1]  # .../no-step-index
mods = {}
for d, _, fs in os.walk(os.path.join(root, 'NoStepIndex')):
    for f in fs:
        if f.endswith('.lean'):
            p = os.path.join(d, f)
            m = os.path.relpath(p, root)[:-5].replace('/', '.')
            src = open(p, encoding='utf-8').read()
            imps = [x for x in re.findall(r'^import\s+(\S+)', src, re.M) if x.startswith('NoStepIndex.')]
            mods[m] = dict(lines=src.count('\n'), imports=imps, path=os.path.relpath(p, root))
rev = collections.defaultdict(set)
for m, v in mods.items():
    for i in v['imports']:
        rev[i].add(m)
def closure(start, edges):
    seen, st = set(), [start]
    while st:
        x = st.pop()
        for y in edges(x):
            if y not in seen:
                seen.add(y); st.append(y)
    return seen
deps = {m: closure(m, lambda x: mods[x]['imports'] if x in mods else []) for m in mods}
users = {m: closure(m, lambda x: rev.get(x, ())) for m in mods}
def kind(m): return 'ex' if '.Examples.' in m else 'th'
out = {}
for m, v in mods.items():
    out[m] = dict(lines=v['lines'], imports=v['imports'], importers=sorted(rev.get(m, ())),
                  deps=sorted(deps[m]), users=sorted(users[m]),
                  th_users=sum(1 for u in users[m] if kind(u) == 'th'),
                  ex_users=sum(1 for u in users[m] if kind(u) == 'ex'))
json.dump(out, open(sys.argv[2], 'w'))
print(len(mods), 'modules', sum(v['lines'] for v in mods.values()), 'lines')
