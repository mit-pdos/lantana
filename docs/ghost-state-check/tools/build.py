#!/usr/bin/env python3
"""Make-like compilation of modules of NoStepIndex, from an overlay over a copy of the package.

Usage: build.py <overlay> <package> <out> [-j N] [--drop FILE] (--all | <module path>...)

<overlay> and <package> are directories that contain `NoStepIndex/`. A module is taken from the
overlay when it has a file there, and from the package otherwise. <out> receives the .olean
files. A module is compiled when its .olean is missing, older than its source, or older than
the .olean of a module it imports. `--drop FILE` names a file with one module path per line:
these are not part of the package any more (`--all` skips them, and importing one is an error).
Module paths are relative to NoStepIndex, without `.lean`.

Run it from a tree whose `lake env` gives the Iris package (or set LAKE_DIR to one).
"""
import concurrent.futures as cf
import os
import re
import subprocess
import sys

args = sys.argv[1:]
overlay, package, out = args[0], args[1], args[2]
args = args[3:]
jobs, drop, roots, all_ = 3, set(), [], False
i = 0
while i < len(args):
    a = args[i]
    if a == '-j':
        jobs = int(args[i + 1]); i += 2
    elif a == '--drop':
        drop = {l.strip() for l in open(args[i + 1]) if l.strip() and not l.startswith('#')}
        i += 2
    elif a == '--all':
        all_ = True; i += 1
    else:
        roots.append(a); i += 1


def src(m):
    p = os.path.join(overlay, 'NoStepIndex', m + '.lean')
    if os.path.exists(p):
        return p, overlay
    return os.path.join(package, 'NoStepIndex', m + '.lean'), package


def modules(root):
    r = os.path.join(root, 'NoStepIndex')
    for d, _, fs in os.walk(r):
        for f in fs:
            if f.endswith('.lean'):
                yield os.path.relpath(os.path.join(d, f), r)[:-5]


if all_:
    roots = sorted((set(modules(overlay)) | set(modules(package))) - drop)

deps, order, seen = {}, [], set()
bad = []


def visit(m, frm=None):
    if m in seen:
        return
    seen.add(m)
    p, _ = src(m)
    if m in drop or not os.path.exists(p):
        bad.append((m, frm))
        deps[m] = []
        return
    s = open(p, encoding='utf-8').read()
    deps[m] = [x.replace('.', '/') for x in re.findall(r'^import NoStepIndex\.([\w.]+)', s, re.M)]
    for x in sorted(deps[m]):
        visit(x, m)
    order.append(m)


for m in roots:
    visit(m)
if bad:
    for m, frm in bad:
        print(f'missing or dropped module {m} (imported by {frm})')
    sys.exit(2)

lake_dir = os.environ.get('LAKE_DIR', os.getcwd())
base = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=lake_dir,
                      capture_output=True, text=True).stdout.strip()
env = dict(os.environ, LEAN_PATH=out + ':' + base)


def olean(m):
    return os.path.join(out, 'NoStepIndex', m + '.olean')


def mtime(p):
    return os.path.getmtime(p) if os.path.exists(p) else -1.0


state = {}  # m -> 'ok' | 'fresh' | 'fail' | 'skip'
logs = {}


def stale(m):
    o = mtime(olean(m))
    if o < 0 or o < mtime(src(m)[0]):
        return True
    return any(state[d] == 'fresh' or mtime(olean(d)) > o for d in deps[m])


def compile_(m):
    p, root = src(m)
    os.makedirs(os.path.dirname(olean(m)), exist_ok=True)
    r = subprocess.run(['lean', '--root=' + root, '-o', olean(m), p], env=env,
                       capture_output=True, text=True)
    txt = (r.stdout + r.stderr).strip()
    if r.returncode != 0 and os.path.exists(olean(m)):
        os.remove(olean(m))
    return m, r.returncode, txt


pending = list(order)
running = {}
with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
    while pending or running:
        progressed = False
        for m in list(pending):
            ds = deps[m]
            if any(state.get(d) in ('fail', 'skip') for d in ds):
                state[m] = 'skip'; pending.remove(m); progressed = True
            elif all(d in state for d in ds):
                pending.remove(m); progressed = True
                if stale(m):
                    running[ex.submit(compile_, m)] = m
                else:
                    state[m] = 'ok'
        if running and not progressed or (running and not pending):
            done, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
            for f in done:
                m, rc, txt = f.result()
                del running[f]
                state[m] = 'fresh' if rc == 0 else 'fail'
                if txt:
                    logs[m] = txt
                tag = 'ok  ' if rc == 0 else 'FAIL'
                kind = 'overlay' if src(m)[1] == overlay else 'package'
                print(f'{tag} {m} ({kind})' + (' [messages]' if txt and rc == 0 else ''), flush=True)

for m in order:
    if m in logs:
        print(f'\n--- {m}\n' + logs[m][:int(os.environ.get('LOGMAX', '3000'))])
n = lambda s: sum(1 for m in order if state[m] == s)
print(f'\nmodules {len(order)}: compiled {n("fresh")}, up to date {n("ok")}, '
      f'failed {n("fail")}, skipped {n("skip")}, with messages '
      f'{sum(1 for m in order if m in logs and state[m] == "fresh")}')
sys.exit(1 if n('fail') or n('skip') else 0)
