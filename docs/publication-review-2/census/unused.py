#!/usr/bin/env python3
"""Usage: unused.py <repository root> <output directory of Census.lean> [<copy of the package to search>].
For every primary declaration that no *named* declaration of the package mentions (census
`users == 0`), look for textual occurrences of its last name component in the places the kernel
census cannot see: `example`s, macros / syntax / elaborators, and the Lean file of the gate that is
outside the library.  Output: unused.tsv (name, module, line, kind, simp, where-seen)."""
import csv, re, sys, pathlib

ROOT = pathlib.Path(sys.argv[1]).resolve()
OUT = pathlib.Path(sys.argv[2]).resolve()
PKG = pathlib.Path(sys.argv[3]).resolve() if len(sys.argv) > 3 else ROOT / 'no-step-index'
files = sorted((PKG / 'NoStepIndex').rglob('*.lean')) + sorted((PKG / 'scripts').glob('*.lean')) \
    + [PKG / 'NoStepIndex.lean', ROOT / 'docs/total-correctness-calls/TotalCalls.lean']

def strip_comments(src: str) -> str:
    out = []; i = 0; n = len(src); depth = 0
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith('--', i):
            while i < n and src[i] != '\n':
                i += 1
            continue
        out.append(src[i]); i += 1
    return ''.join(out)

START = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|scoped|local|unsafe|partial|nonrec)\s+)*'
                   r'(theorem|lemma|def|abbrev|instance|structure|class|inductive|example|macro_rules|macro|syntax|elab_rules|elab|notation|infixl|infixr|infix|prefix|postfix|declare_syntax_cat|open|namespace|section|end|variable|universe|attribute|export|initialize|set_option|deriving|mutual|run_cmd|run_meta|#\w+)\b')
HIDDEN = {'example', 'macro_rules', 'macro', 'syntax', 'elab_rules', 'elab', 'notation', 'infixl', 'infixr',
          'infix', 'prefix', 'postfix', 'run_cmd', 'run_meta', 'initialize', 'attribute', 'export', 'open'}

hidden_text = {}      # kind -> list of (file, text)
for f in files:
    src = strip_comments(f.read_text())
    kind = None; buf = []
    def flush():
        if kind and (kind in HIDDEN or kind.startswith('#')) and buf:
            hidden_text.setdefault(kind if not kind.startswith('#') else '#cmd', []).append((f.name, '\n'.join(buf)))
    for line in src.split('\n'):
        m = START.match(line)
        if m:
            flush(); kind = m.group(1); buf = [line]
        else:
            buf.append(line)
    flush()
    # gate programs and the outside file: everything in them is invisible to the census
    if 'scripts/' in str(f) or 'docs/' in str(f):
        hidden_text.setdefault('gate-file', []).append((f.name, src))

def word(name):
    return re.compile(r'(?<![A-Za-z0-9_\'!?])' + re.escape(name) + r'(?![A-Za-z0-9_\'!?])')

rows = list(csv.DictReader(open(OUT / 'census.tsv'), delimiter='\t'))
out = []
for r in rows:
    if int(r['users']) != 0:
        continue
    last = r['name'].split('.')[-1]
    pat = word(last)
    seen = {}
    for kind, chunks in hidden_text.items():
        c = sum(len(pat.findall(t)) for _, t in chunks)
        if c:
            seen[kind] = c
    out.append((re.sub(r'^_private\..*?\.0\.', '', r['name']).removeprefix('NoStepIndex.'), r['module'].removeprefix('NoStepIndex.'), r['line'], r['kind'],
                r['simp'], ' '.join(f'{k}:{v}' for k, v in sorted(seen.items()))))
w = csv.writer(open(OUT / 'unused.tsv', 'w'), delimiter='\t', lineterminator='\n')
w.writerow(['name', 'module', 'line', 'kind', 'simp', 'seen_in_hidden_places'])
w.writerows(out)
tot = len(out); none = sum(1 for o in out if not o[5])
print(f'declarations with no named user: {tot}; of these with no occurrence in examples/macros/gate files either: {none}')
