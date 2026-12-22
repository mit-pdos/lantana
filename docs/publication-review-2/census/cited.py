#!/usr/bin/env python3
"""Usage: cited.py <repository root> <output directory of Census.lean>.
Add to unused.tsv, for each declaration, the documents that cite its name (last component,
backticked or as part of a backticked qualified name)."""
import csv, re, pathlib, sys, collections
ROOT = pathlib.Path(sys.argv[1]).resolve()
OUT = pathlib.Path(sys.argv[2]).resolve()
docs = {'README': ROOT/'no-step-index/README.md', '2F': ROOT/'docs/two-foundations.md', 'CK': ROOT/'docs/consistent-knowledge.md',
        'usage': ROOT/'docs/no-step-index-usage.md', 'guide': ROOT/'docs/no-step-index-review-guide.md',
        'iface': ROOT/'docs/no-step-index-interface.md', 'total': ROOT/'docs/total-correctness-calls.md'}
text = {k: p.read_text() for k, p in docs.items()}
# also the Lean comments of the package (module docstrings cite main statements)
lean_comments = []
for f in sorted((ROOT/'no-step-index/NoStepIndex').rglob('*.lean')):
    src = f.read_text()
    lean_comments.append(' '.join(re.findall(r'/-[-!]?(.*?)-/', src, flags=re.S)))
text['comments'] = '\n'.join(lean_comments)
rows = list(csv.reader(open(OUT / 'unused.tsv'), delimiter='\t'))
hdr, rows = rows[0], rows[1:]
out = [hdr + ['cited_in']]
for r in rows:
    last = r[0].split('.')[-1]
    # qualified with the previous component when there is one, to avoid homonyms: match `...Prev.last` or bare `last`
    pat = re.compile(r'`[^`\n]*(?<![A-Za-z0-9_\'])' + re.escape(last) + r'(?![A-Za-z0-9_\'])[^`\n]*`')
    cited = [k for k, t in text.items() if pat.search(t)]
    out.append(r + [' '.join(cited)])
# the named examples are not declarations of the package
out = [r for r in out if not re.search(r'(^|\.)ex_[A-Za-z0-9]+_L\d+$', r[0])]
csv.writer(open(OUT / 'unreferenced.tsv', 'w'), delimiter='\t', lineterminator='\n').writerows(out)
(OUT / 'unused.tsv').unlink()
def part(m):
    a = m.split('.')
    return a[0] + '/' + a[1] if a[0] == 'HeapLang' and len(a) > 1 and a[1] in ('Sig', 'Lib') else a[0]
t = collections.Counter(); nowhere = [r for r in out[1:] if r[5] == '']
for r in nowhere:
    t[(part(r[1]), r[3].removeprefix('private '))] += 1
    if r[3].endswith('theorem') and r[6] == '': t[(part(r[1]), 'theorem, cited nowhere')] += 1
print(f'declarations that no named declaration mentions: {len(out) - 1}; of these, in no example, macro or gate file either: {len(nowhere)}')
for p in sorted({k[0] for k in t}):
    print(f'  {p:14s} theorems {t[(p, "theorem")]:3d} (cited in no document or comment {t[(p, "theorem, cited nowhere")]:3d})  instances {t[(p, "instance")]:3d}  definitions {t[(p, "def")] + t[(p, "abbrev")]:3d}')
