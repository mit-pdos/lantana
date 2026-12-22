#!/usr/bin/env python3
"""Check C28 of the review (the census, README "Method"): the three `@[simp]` lemmas of the package
that no declaration mentions (`dec_mk`, `lift_inj`, `WithNative.extend_inl`) are used by no call
of `simp` either.  A call that names a lemma is seen by the census; a call that takes it from the
default simp set is not seen when the lemma holds by `rfl`.  So: every file with a tactic that
reads the default simp set (`simp`, `simpa`, `simp_all`, `grind`, without `only`) is elaborated
again with the attribute erased from the three lemmas.

Usage, from `no-step-index/` (built):  python3 ../docs/publication-review-2/checks/c28-simp-attributes.py
Expected: one line `ok` per file and "all N files elaborate without the three attributes".
Writes one temporary file outside the package and removes it."""
import pathlib
import re
import subprocess
import sys
import tempfile

NAMES = ['NoStepIndex.dec_mk', 'NoStepIndex.lift_inj', 'NoStepIndex.WithNative.extend_inl']
USES = re.compile(r'(?<![\w.\[])(simp_all|simpa|simp|grind)(?!\w)(?![!?]?\s+only\b)')
SECTION = re.compile(r'^@\[expose\] public (noncomputable )?section[ \t]*$', re.M)
UNKNOWN = re.compile(r'[Uu]nknown (constant|identifier)[^\n]*')

def code(text):
    text = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), text, flags=re.S)
    return re.sub(r'--.*', '', text)

files = [p for p in sorted(pathlib.Path('NoStepIndex').rglob('*.lean')) if USES.search(code(p.read_text()))]
failed = 0
with tempfile.TemporaryDirectory() as tmp:
    copy = pathlib.Path(tmp) / 'Erased.lean'
    for p in files:
        src = p.read_text()
        m = SECTION.search(src)
        if not m:
            print(f'FAIL {p}: no section line'); failed += 1; continue
        names = list(NAMES)
        while True:           # a lemma that the file does not import is not in scope: erase the others
            erase = ''.join(f'attribute [-simp] {n}\n' for n in names)
            copy.write_text(src[:m.end()] + '\n' + erase + src[m.end():])
            r = subprocess.run(['lake', 'env', 'lean', str(copy)], capture_output=True, text=True)
            out = r.stdout + r.stderr
            gone = [n for n in names if any(n.split('.')[-1] in u.group(0) for u in UNKNOWN.finditer(out))]
            if r.returncode == 0 or not gone:
                break
            names = [n for n in names if n not in gone]
        ok = r.returncode == 0
        failed += not ok
        print(('ok   ' if ok else 'FAIL ') + f'{p} (erased: ' + ', '.join(n.split('.')[-1] for n in names) + ')'
              + ('' if ok else '\n' + out[:600]), flush=True)
print(f'all {len(files)} files elaborate without the three attributes' if not failed else f'{failed} of {len(files)} files fail')
sys.exit(1 if failed else 0)
