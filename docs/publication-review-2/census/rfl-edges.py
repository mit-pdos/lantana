#!/usr/bin/env python3
"""Usage: rfl-edges.py <output directory of Census.lean> <copy of the package the census ran on>.
Adds to the census the uses that the kernel does not record: a theorem proved by `rfl` that a
`simp` or `dsimp` call names leaves no reference in the proof term.  For each theorem of
rfl-theorems.txt (written by RflTheorems.lean), every mention of its name in the code of the
package (comments removed; a qualified mention must agree with the name) is a use by the
declaration around it.  The uses that edges.tsv does not have are appended to it, written to
rfl-edges.tsv (used, user, module, line, text), and counted in census.tsv.  Run once, after
Census.lean and before closure.py; a second run adds nothing."""
import bisect
import collections
import csv
import pathlib
import re
import sys

OUT = pathlib.Path(sys.argv[1])
PKG = pathlib.Path(sys.argv[2]) / 'NoStepIndex'
PARTS = [('Tests.', 'tests'), ('Examples.', 'examples'), ('Limits.', 'limits'), ('Extensions.', 'ext'),
         ('ProofMode.', 'pm'), ('HeapLang.Lib.', 'hllib'), ('HeapLang.Sig.', 'sig'), ('HeapLang.', 'hl'),
         ('Lib.', 'lib'), ('Prelude.', 'prelude')]

def part(module):
    s = module.removeprefix('NoStepIndex.')
    for prefix, name in PARTS:
        if s.startswith(prefix):
            return name
    return 'path' if s.startswith(('Model.', 'ProgramLogic.')) or s == 'IProp' else 'root'

def code(text):
    text = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), text, flags=re.S)
    return re.sub(r'--.*', '', text).splitlines()

with open(OUT / 'census.tsv') as f:
    reader = csv.DictReader(f, delimiter='\t')
    fields, rows = reader.fieldnames, list(reader)
row = {r['name']: r for r in rows}
decls = collections.defaultdict(list)          # module -> sorted (line, name)
for r in rows:
    decls[r['module']].append((int(r['line']), r['name']))
for m in decls:
    decls[m].sort()
have = set()
for line in open(OUT / 'edges.tsv'):
    p = line.rstrip('\n').split('\t')
    if len(p) == 3:
        have.add((p[0], p[1]))
src = {'NoStepIndex.' + str(p.relative_to(PKG))[:-5].replace('/', '.'): code(p.read_text())
       for p in PKG.rglob('*.lean')}

new = {}                                        # (used, user) -> (module, line, text)
for name in (OUT / 'rfl-theorems.txt').read_text().split():
    if name not in row:
        continue
    last = name.split('.')[-1]
    mention = re.compile(r"(?<![\w.'])((?:\w+\.)*)" + re.escape(last) + r"(?![\w'])")
    for module, lines in src.items():
        for i, text in enumerate(lines, 1):
            for m in mention.finditer(text):
                prefix = m.group(1).rstrip('.')
                if prefix and not ('.' + name).endswith('.' + prefix + '.' + last):
                    continue
                k = bisect.bisect_right(decls[module], (i, chr(0x10ffff))) - 1
                if k < 0:
                    continue
                user = decls[module][k][1]
                if user != name and (name, user) not in have:
                    new.setdefault((name, user), (module, i, text.strip()))

with open(OUT / 'edges.tsv', 'a') as f:
    for (used, user), (module, _, _) in sorted(new.items()):
        f.write(f'{used}\t{user}\t{module}\n')
        r = row[used]
        r['users'] = str(int(r['users']) + 1)
        if module == r['module']:
            r['same_module'] = str(int(r['same_module']) + 1)
        r[part(module)] = str(int(r[part(module)]) + 1)
        r['sample_users'] = ', '.join(x for x in [r['sample_users'], user] if x)
with open(OUT / 'census.tsv', 'w') as f:
    w = csv.DictWriter(f, fieldnames=fields, delimiter='\t', lineterminator='\n', quoting=csv.QUOTE_NONE,
                       quotechar=None, escapechar=None)
    w.writeheader()
    w.writerows(rows)
mode = 'a' if (OUT / 'rfl-edges.tsv').exists() else 'w'
with open(OUT / 'rfl-edges.tsv', mode) as f:
    if mode == 'w':
        f.write('used\tuser\tmodule\tline\ttext\n')
    for (used, user), (module, i, text) in sorted(new.items()):
        f.write(f'{used}\t{user}\t{module}\t{i}\t{text}\n')
print(f'uses of rfl theorems that the kernel does not record: {len(new)} '
      f'({len({u for u, _ in new})} theorems)')
