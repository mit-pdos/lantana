#!/usr/bin/env python3
"""Check of the review (chapter 7, G2): the Lean code blocks of the package's documents against the
sources.  For each fenced block tagged `lean`, every line that is not a comment is looked up, with
its white space normalized, among the lines of the package and of the pinned Iris-Lean.
Usage, from the repository: python3 docs/publication-review-2/checks/doc-code.py
Expected today: every line of the 21 blocks of the usage guide is in the package or in Iris-Lean;
the lines of the other documents that are in neither are elisions (`..`) and displayed formulas."""
import pathlib
import re

def lines_of(root):
    out = set()
    for f in pathlib.Path(root).rglob('*.lean'):
        try:
            out |= {' '.join(ln.split()) for ln in f.read_text().splitlines() if ln.strip()}
        except (UnicodeDecodeError, OSError):
            pass
    return out

src = lines_of('no-step-index/NoStepIndex') | lines_of('docs/total-correctness-calls')
up = lines_of('.lake/packages/iris')
for d in ('docs/no-step-index-usage.md', 'docs/two-foundations.md', 'docs/consistent-knowledge.md',
          'docs/total-correctness-calls.md', 'no-step-index/README.md'):
    text = pathlib.Path(d).read_text()
    blocks = [(text.count('\n', 0, m.start()) + 1, m.group(2)) for m in
              re.finditer(r'^[ \t]*```(lean4?)\n(.*?)^[ \t]*```[ \t]*$', text, re.S | re.M)]
    total = own = upstream = 0
    neither = []
    for line, b in blocks:
        for ln in b.splitlines():
            t = ' '.join(ln.split())
            if not t or t.startswith('--'):
                continue
            total += 1
            if t in src:
                own += 1
            elif t in up:
                upstream += 1
            else:
                neither.append((line, t))
    print(f'{d}: {len(blocks)} Lean blocks, {total} lines: {own} in the package, '
          f'{upstream} in Iris-Lean, {len(neither)} in neither')
    for line, t in neither:
        print(f'    block at l. {line}: {t[:100]}')
