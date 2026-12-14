#!/usr/bin/env python3
"""The kept set of the cleanup plan against the import graph.

    python3 kept-set.py GRAPH.json

Reads `drop-theory.txt` and `drop-examples.txt` beside this script (the files that go, by
`docs/cleanup/no-step-index-cleanup-plan.md`) and the import graph of `graph.py`, and prints

- the sizes of the kept and the dropped parts;
- the kept modules that import a module that goes: the imports to cut before the deletion;
- the kept theory modules that no kept example reaches.

A file of the lists that is already deleted is skipped, so the script can be rerun as the
cleanup proceeds.  `Model/Regimes/Monotone.lean` and `Measure.lean` are not in the lists: they
move to `Model/Knowledge/`.
"""
import json, os, sys

here = os.path.dirname(os.path.abspath(__file__))
PKG = 'no-step-index/'


def modules(name):
    with open(os.path.join(here, name)) as fh:
        return [line.strip()[len(PKG):-len('.lean')].replace('/', '.') for line in fh if line.strip()]


graph = json.load(open(sys.argv[1]))
drop_theory, drop_examples = modules('drop-theory.txt'), modules('drop-examples.txt')
dropped = set(drop_theory) | set(drop_examples)
gone = sorted(m for m in dropped if m not in graph)
dropped &= set(graph)


def is_example(m):
    return '.Examples.' in m


def size(ms):
    ms = list(ms)
    return f"{len(ms)} files, {sum(graph[m]['lines'] for m in ms)} lines"


kept = [m for m in graph if m not in dropped]
print("theory:    kept", size(m for m in kept if not is_example(m)),
      "| to drop", size(m for m in dropped if not is_example(m)))
print("examples:  kept", size(m for m in kept if is_example(m)),
      "| to drop", size(m for m in dropped if is_example(m)))
if gone:
    print(f"already deleted: {len(gone)} of the {len(drop_theory) + len(drop_examples)} listed files")

print("\nkept modules that import a module that goes:")
found = False
for m in sorted(kept):
    bad = [i for i in graph[m]['imports'] if i in dropped]
    if bad:
        found = True
        print(f"  {m}  <-  {', '.join(bad)}")
if not found:
    print("  none")

reached, stack = set(), [m for m in kept if is_example(m)]
while stack:
    m = stack.pop()
    if m in reached:
        continue
    reached.add(m)
    stack.extend(i for i in graph[m]['imports'] if i in graph)
print("\nkept theory modules that no kept example reaches:")
rest = [m for m in sorted(kept) if not is_example(m) and m not in reached and m.count('.') > 0]
for m in rest:
    print(f"  {m}  ({graph[m]['lines']} lines)")
if not rest:
    print("  none")
