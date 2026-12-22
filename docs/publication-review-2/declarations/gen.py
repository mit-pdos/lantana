#!/usr/bin/env python3
"""Usage: gen.py <repository root> <output directory of census/Census.lean (with edges.tsv)> <this directory>.

Writes the per-declaration tables of the review: one Markdown file per area with one table per source file,
and declarations.tsv (the same rows, machine-readable).  A row is one user-written declaration of the package.

Columns
  Users    how many declarations mention it (kernel level; `example`s count), by part of the package.
  Reach    C  in the dependency closure of the case studies and libraries (Examples/, HeapLang/Lib/)
           I  not C, but in the closure of the interface (HeapLang/Sig/, HeapLang/, ProofMode/)
           E  only in the closure of Lib/ or Extensions/
           L  only in the closure of Limits/
           T  only in the closure of Tests/
           –  in the closure of nothing outside its own part (for a leaf part: not applicable, blank)
  Cited    D  a document cites it (README, two-foundations, consistent-knowledge, usage, review guide, total calls)
  Verdict  the review's judgment; the rules are in rules.py, first match wins, and a row whose verdict comes from
           the default for its Reach (and not from a rule that names it) is marked with `·`.
"""
import csv, collections, pathlib, re, sys
ROOT = pathlib.Path(sys.argv[1]).resolve(); CEN = pathlib.Path(sys.argv[2]).resolve(); OUT = pathlib.Path(sys.argv[3]).resolve()
sys.path.insert(0, str(OUT))
from rules import RULES, AREAS, FILE_NOTES, DROP_WITH_USER

rows = list(csv.DictReader(open(CEN / 'census.tsv'), delimiter='\t'))
EX = re.compile(r'(^|\.)ex_[A-Za-z0-9]+_L\d+$')
rows = [r for r in rows if not EX.search(r['name'])]
def pretty(n): return re.sub(r'^_private\..*?\.0\.', '', n).removeprefix('NoStepIndex.')
def part(m):
    s = m.removeprefix('NoStepIndex.')
    for pre, name in [('Tests.', 'tests'), ('Examples.', 'examples'), ('Limits.', 'limits'), ('Extensions.', 'ext'),
                      ('ProofMode.', 'pm'), ('HeapLang.Lib.', 'hllib'), ('HeapLang.Sig.', 'sig'), ('HeapLang', 'hl'),
                      ('Lib.', 'lib'), ('Prelude.', 'prelude')]:
        if s.startswith(pre): return name
    if s.startswith('Model.') or s.startswith('ProgramLogic.') or s == 'IProp': return 'path'
    return 'root'
mod = {r['name']: r['module'] for r in rows}
allmod = {r['name']: r['module'] for r in csv.DictReader(open(CEN / 'census.tsv'), delimiter='\t')}
uses = collections.defaultdict(set)
for l in open(CEN / 'edges.tsv'):
    p = l.rstrip('\n').split('\t')
    if len(p) == 3: uses[p[1]].add(p[0])
SYNT = lambda n: '«' in n or n.split('.')[-1].startswith(('term', 'tactic', 'unexpand', 'delab', 'command')) or '_aux' in n.split('.')[-1]
def closure(parts):
    """The declarations that some declaration of the given parts uses, directly or not (a declaration of those parts
    is in it only if another one uses it)."""
    seen = set(); stack = [n for n in allmod if part(allmod[n]) in parts]
    while stack:
        n = stack.pop()
        for u in uses.get(n, ()):
            if u not in seen: seen.add(u); stack.append(u)
    return seen
cC = closure({'examples', 'hllib'})
cI = closure({'examples', 'hllib', 'sig', 'hl', 'pm'})
cE = closure({'examples', 'hllib', 'sig', 'hl', 'pm', 'lib', 'ext'})
cL = closure({'examples', 'hllib', 'sig', 'hl', 'pm', 'lib', 'ext', 'limits'})
cT = closure({'examples', 'hllib', 'sig', 'hl', 'pm', 'lib', 'ext', 'limits', 'tests'})
# PF: reached by the user's side only through a declaration whose name mentions `PreservesFits` (finding T2)
def closure_without(parts, banned):
    seen = set(); stack = [n for n in allmod if part(allmod[n]) in parts and not banned(n)]
    while stack:
        n = stack.pop()
        for u in uses.get(n, ()):
            if u not in seen and not banned(u): seen.add(u); stack.append(u)
    return seen
_pf = re.compile('[Pp]reservesFits')
cI_cut = closure_without({'examples', 'hllib', 'sig', 'hl', 'pm'}, lambda n: bool(_pf.search(n)))
PF = {n for n in cI if n not in cI_cut}
LEAF = {'tests', 'examples', 'limits', 'root'}
def reach(n):
    if part(mod[n]) in LEAF or SYNT(n): return ''
    for c, k in ((cC, 'C'), (cI, 'I'), (cE, 'E'), (cL, 'L'), (cT, 'T')):
        if n in c: return k
    return '–'

# citations
docs = {'README': ROOT/'no-step-index/README.md', '2F': ROOT/'docs/two-foundations.md', 'CK': ROOT/'docs/consistent-knowledge.md',
        'usage': ROOT/'docs/no-step-index-usage.md', 'guide': ROOT/'docs/no-step-index-review-guide.md',
        'total': ROOT/'docs/total-correctness-calls.md'}
ticks = set()
for p in docs.values():
    for m in re.finditer(r'`([^`\n]+)`', p.read_text()):
        for w in re.findall(r"[A-Za-z_][A-Za-z0-9_'.!?]*", m.group(1)):
            ticks.add(w); ticks.add(w.split('.')[-1])
def cited(n):
    q = pretty(n)
    return 'D' if (q in ticks or q.split('.')[-1] in ticks) else ''

PARTS = ['path', 'prelude', 'pm', 'ext', 'lib', 'hl', 'sig', 'hllib', 'examples', 'tests', 'limits', 'root']
def users_str(r):
    t = int(r['users'])
    if t == 0: return '0'
    b = ', '.join(f'{p} {r[p]}' for p in PARTS if int(r[p]))
    return f'{t} ({b})'

DEFAULT = {'C': ('keep', ''), 'I': ('keep', 'no case study or library reaches it'), 'E': ('keep', 'Lib/Extensions only'),
           'L': ('keep', 'limits only'), 'T': ('keep', 'tests only'), '–': ('drop', 'no user'), '': ('keep', '')}
API = {'sig', 'hllib'}       # parts whose declarations are an interface: an unused one is flagged, not dropped by default
def verdict(r, rc, ci):
    m = r['module'].removeprefix('NoStepIndex.'); n = pretty(r['name']); p = part(r['module'])
    for mre, nre, kinds, reaches, v, note in RULES:
        if mre and not re.search(mre, m): continue
        if nre and not re.search(nre, n): continue
        if kinds and not any(k in r['kind'] for k in kinds): continue
        if reaches and not (rc in reaches or ('PF' in reaches and r['name'] in PF)): continue
        return v, (note or "reached by the user's side only through the `PreservesFits` obligation (T2)"), False
    v, note = DEFAULT[rc]
    if rc == '–':
        if 'instance' in r['kind']: v, note = 'test', 'an instance that nothing in the package selects'
        elif p in API: v, note = 'keep', 'part of an interface; nothing in the package uses it'
        elif ci: v, note = 'keep', 'no user; a statement the documents cite'
    elif rc == 'T' and p in API: note = 'part of an interface; tests only'
    return v, note, True

table = []
for r in rows:
    rc = reach(r['name']); ci = cited(r['name'])
    v, note, dflt = verdict(r, rc, ci)
    table.append(dict(module=r['module'].removeprefix('NoStepIndex.'), line=int(r['line'] or 0), name=pretty(r['name']), kind=r['kind'],
                      users=users_str(r), nusers=int(r['users']), reach=rc, cited=ci, verdict=v, note=note, default=dflt, part=part(r['module']),
                      raw=r['name']))
table.sort(key=lambda t: (t['module'], t['line']))

# A dropped declaration has no user that stays: every declaration that mentions it is dropped too, or is an `example`
# (which has no row), or rules.py says in DROP_WITH_USER what its user does instead.  The note of the row says which.
used_by = collections.defaultdict(set)
for user, used in uses.items():
    for u in used:
        if u != user: used_by[u].add(user)
row_of = {t['raw']: t for t in table}
def names(ns):
    ns = sorted(pretty(n) for n in ns)
    return ', '.join(f'`{n}`' for n in ns[:3]) + (f' and {len(ns) - 3} more' if len(ns) > 3 else '')
inconsistent = []
for t in table:
    if t['verdict'] != 'drop': continue
    us = used_by.get(t['raw'], set())
    named = {u for u in us if u in row_of}; examples = {u for u in us if EX.search(u)}
    stay = {u for u in named if row_of[u]['verdict'] != 'drop'}
    if t['name'] in DROP_WITH_USER:
        t['note'] += '; ' + DROP_WITH_USER[t['name']]
        continue
    if stay:
        inconsistent.append(f"{t['module']}: {t['name']} is dropped and used by " + names(stay))
        continue
    more = ''
    if named: more = 'used only by ' + names(named) + ', dropped too'
    if examples:
        files = ', '.join(sorted({'`' + allmod[e].removeprefix('NoStepIndex.').replace('.', '/') + '.lean`' for e in examples}))
        more += (', and by ' if named else 'used only by ') + f"{len(examples)} `example`{'s' if len(examples) > 1 else ''} of {files}"
    if more:
        t['note'] = more if t['note'] == 'no user' else t['note'] + '; ' + more
unused_exceptions = sorted(set(DROP_WITH_USER) - {t['name'] for t in table if t['verdict'] == 'drop'})

# A declaration that moves up has no user that stays below: when the note of a `move` (or `merge`) row names a
# directory of the package, every declaration that mentions the row is, after its own move, in a layer that may
# import that directory.  The layers are those of the package's scripts/check-layers.py, coarsened to one number.
LAYER = [('Prelude', 0), ('Model', 1), ('IProp', 1), ('ProgramLogic', 2), ('ProofMode', 3), ('Extensions', 3), ('Lib', 3),
         ('HeapLang/Sig', 5), ('HeapLang/Lib', 6), ('HeapLang', 4), ('Examples', 7), ('Tests', 8), ('Limits', 8)]
def layer(path):
    return next(k for pre, k in LAYER if path == pre or path.startswith(pre + '/'))
DEST = re.compile(r'`((?:' + '|'.join(pre for pre, _ in LAYER) + r')/[^`]*)`')
def place(t):
    """Where the declaration is after the review's verdict: the last directory its note names, for a move or a merge."""
    m = DEST.findall(t['note']) if t['verdict'] in ('move', 'merge') else []
    return m[-1] if m else t['module'].replace('.', '/')
for t in table:
    if t['verdict'] != 'move' or not DEST.search(t['note']): continue
    below = {u for u in used_by.get(t['raw'], ()) if u in row_of and row_of[u]['verdict'] != 'drop'
             and layer(place(row_of[u])) < layer(place(t))}
    if below:
        inconsistent.append(f"{t['module']}: {t['name']} moves to {place(t)} and is used below it by " + names(below))
if inconsistent or unused_exceptions:
    print('\n'.join(inconsistent + [f'DROP_WITH_USER names {n}, which is not a dropped declaration' for n in unused_exceptions]))
    sys.exit('the verdicts are not consistent: fix rules.py')
with open(OUT / 'declarations.tsv', 'w') as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n')
    w.writerow(['module', 'line', 'declaration', 'kind', 'users', 'reach', 'cited', 'verdict', 'by_default', 'note'])
    for t in table:
        w.writerow([t['module'], t['line'], t['name'], t['kind'], t['users'], t['reach'], t['cited'], t['verdict'], 'default' if t['default'] else 'rule', t['note']])

def lines_of(m):
    p = ROOT / 'no-step-index' / (('NoStepIndex.' + m).replace('.', '/') + '.lean')
    return sum(1 for _ in open(p)) if p.exists() else 0
LEGEND = ("Columns: **Users** = declarations that mention it, by part (kernel level, `example`s included). "
          "**Reach**: `C` in the closure of the case studies and libraries (`Examples/`, `HeapLang/Lib/`); `I` only in the closure of the "
          "interface (`HeapLang/Sig/`, `HeapLang/`, `ProofMode/`); `E` only of `Lib/` or `Extensions/`; `L` only of `Limits/`; `T` only of "
          "`Tests/`; `–` of nothing. **D** = cited in a document. **Verdict**: `keep`, `move`, `merge`, `drop`, `rename`, `test` "
          "(keep, but nothing exercises it), `decide` (depends on a finding of the report); a trailing `·` marks a verdict that is the "
          "default for the row's Reach and not a rule that names the declaration.\n")
by_mod = collections.defaultdict(list)
for t in table: by_mod[t['module']].append(t)
summary = collections.Counter()
for fname, title, pred in AREAS:
    mods = sorted(m for m in by_mod if pred(m))
    out = [f'# Declarations: {title}\n', LEGEND]
    n = 0
    for m in mods:
        ts = by_mod[m]; n += len(ts)
        out.append(f'\n## `{m.replace(".", "/")}.lean` — {lines_of(m)} lines, {len(ts)} declarations\n')
        if m in FILE_NOTES: out.append(FILE_NOTES[m] + '\n')
        leaf = ts[0]['part'] in LEAF
        if leaf:
            out.append('| Line | Declaration | Kind | Users | D | Verdict | Note |\n|---:|---|---|---|---|---|---|')
        else:
            out.append('| Line | Declaration | Kind | Users | Reach | D | Verdict | Note |\n|---:|---|---|---|:-:|:-:|---|---|')
        for t in ts:
            v = t['verdict'] + ('·' if t['default'] else '')
            summary[(fname, t['verdict'])] += 1
            nm = '`' + t['name'].replace('|', '\\|') + '`'
            if leaf: out.append(f"| {t['line']} | {nm} | {t['kind']} | {t['users']} | {t['cited']} | {v} | {t['note']} |")
            else: out.append(f"| {t['line']} | {nm} | {t['kind']} | {t['users']} | {t['reach']} | {t['cited']} | {v} | {t['note']} |")
    (OUT / fname).write_text('\n'.join(out) + '\n')
    print(f'{fname}: {len(mods)} files, {n} declarations')
vs = sorted({k[1] for k in summary})
print('verdicts by area: ' + ' '.join(vs))
for fname, _, _ in AREAS:
    print(f'  {fname:28s} ' + ' '.join(f'{v}={summary[(fname, v)]}' for v in vs if summary[(fname, v)]))
tot = collections.Counter(t['verdict'] for t in table); dfl = collections.Counter(t['verdict'] for t in table if t['default'])
print('all: ' + ', '.join(f'{v}={tot[v]} (default {dfl[v]})' for v in vs))
rc = collections.Counter((t['part'], t['reach']) for t in table)
for p in ['path', 'prelude', 'pm', 'ext', 'lib', 'hl', 'sig', 'hllib']:
    print(f'  reach {p:8s} ' + ' '.join(f'{k}={rc[(p, k)]}' for k in ['C', 'I', 'E', 'L', 'T', '–'] if rc[(p, k)]))
