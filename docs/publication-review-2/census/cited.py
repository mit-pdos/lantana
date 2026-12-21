#!/usr/bin/env python3
"""Add to unused.tsv, for each declaration, the documents that cite its name (last component,
backticked or as part of a backticked qualified name)."""
import csv, re, pathlib
ROOT = pathlib.Path('/work/wt/lantana-publication-review-2')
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
rows = list(csv.reader(open('unused.tsv'), delimiter='\t'))
hdr, rows = rows[0], rows[1:]
out = [hdr + ['cited_in']]
for r in rows:
    last = r[0].split('.')[-1]
    # qualified with the previous component when there is one, to avoid homonyms: match `...Prev.last` or bare `last`
    pat = re.compile(r'`[^`\n]*(?<![A-Za-z0-9_\'])' + re.escape(last) + r'(?![A-Za-z0-9_\'])[^`\n]*`')
    cited = [k for k, t in text.items() if pat.search(t)]
    out.append(r + [' '.join(cited)])
csv.writer(open('unused2.tsv', 'w'), delimiter='\t', lineterminator='\n').writerows(out)
