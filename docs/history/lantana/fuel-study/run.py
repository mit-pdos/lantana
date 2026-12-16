#!/usr/bin/env python3
"""run.py FILE.lean [REPS] -- the least user+system CPU time of `lean --profile FILE.lean` over
REPS runs (default 2), the number of errors, and the cumulative times of the profile categories
that matter here.  Needs `. docs/history/lantana/fuel-study/env.sh`."""
import os, re, resource, subprocess, sys
f = sys.argv[1]
reps = int(sys.argv[2]) if len(sys.argv) > 2 else 2
best, out = None, ''
for _ in range(reps):
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    p = subprocess.run([os.environ['LEAN'], '--profile', f], capture_output=True, text=True)
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    t = (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)
    out = p.stdout + p.stderr
    best = t if best is None else min(best, t)
cats = ['grind', 'grind simp', 'simp', 'tactic execution', 'type checking',
        'instantiate metavars', 'typeclass inference IPM', 'typeclass inference']
vals = []
for c in cats:
    m = re.search(r'^\s*' + re.escape(c) + r' ([0-9.]+)(ms|s)\s*$', out, re.M)
    if m:
        vals.append(f'{c}={float(m.group(1)) * (1000 if m.group(2) == "s" else 1):.0f}ms')
errors = [l for l in out.split('\n') if re.search(r': error', l)]
print(f'{os.path.basename(f)}: cpu={best:.2f}s errors={len(errors)} | ' + ' '.join(vals),
      flush=True)
for l in errors[:3]:
    print('   ', l[:200])
