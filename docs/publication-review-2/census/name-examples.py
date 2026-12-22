#!/usr/bin/env python3
"""Give the `example`s of a copy of the package a name, so that the kernel sees what they use.

Usage: name-examples.py <copy of no-step-index> [--props FILE] [--keep-def FILE] [--guarded FILE|ALL] [--skip FILE]

An `example` at line n of `X.lean` becomes the declaration `ex_X_Ln`:

* `theorem ex_X_Ln` if FILE of `--props` lists it (lines `<module>\\t<name>`: the examples whose
  statement is a proposition, as `PropExamples.lean` prints them from a first build);
* `noncomputable def ex_X_Ln` otherwise (the first build names every example this way), and for
  the examples of `--keep-def`: a proof that uses a section variable its statement does not
  mention elaborates as an `example` or a `def` and not as a `theorem`.

Why two kinds. Lean abstracts the proofs inside a `def` into auxiliary theorems and reuses an
earlier auxiliary theorem with the same statement (`Lean.Meta.mkAuxTheorem`, `cache := true`);
the proof written at the second place is then not in the environment, and what it uses leaves no
trace. Two `example`s with one statement in one file are common in tests ("the same goal, by two
tactics"). A `theorem` is stored as written.

An `example` under `#guard_msgs` (possibly through `set_option … in` / `open … in` lines) pins
messages. It is named, as a theorem, only if `--guarded` lists it (or is `ALL`) and `--skip` does
not: the examples whose pinned messages are the same under a name, found by building
(`guarded-named.txt`). The others stay examples; most of them pin an error, and a declaration
with an error is not in the environment under any name."""
import re, pathlib, sys

args = sys.argv[1:]
def opt(name):
    if name in args:
        i = args.index(name); v = args[i + 1]; del args[i:i + 2]; return v
    return None
props_file, guarded_file, skip_file, keep_file = opt('--props'), opt('--guarded'), opt('--skip'), opt('--keep-def')
base = pathlib.Path(args[0])
root = base / 'NoStepIndex'

def read_list(f):
    if f is None or f == 'ALL':
        return set()
    return {tuple(l.split('\t')[:2]) for l in pathlib.Path(f).read_text().split('\n') if l.strip()}
props, guarded, skip = read_list(props_file) - read_list(keep_file), read_list(guarded_file), read_list(skip_file)
all_guarded = guarded_file == 'ALL'

theorems = defs = guarded_named = kept = files = 0
IN = re.compile(r'^\s*(set_option|open|omit|variable|include|universe)\b.*\bin\s*$')
for f in sorted(root.rglob('*.lean')):
    lines = f.read_text().split('\n')
    stem = re.sub(r'[^A-Za-z0-9]', '', f.stem)
    module = '.'.join(f.relative_to(base).with_suffix('').parts)
    changed = need_option = False
    for i, l in enumerate(lines):
        m = re.match(r'^(\s*)(noncomputable\s+)?example\b', l)
        if not m:
            continue
        name = f'ex_{stem}_L{i + 1}'
        key = (module, name)
        j = i - 1
        while j >= 0 and (lines[j].strip() == '' or IN.match(lines[j])):
            j -= 1
        if j >= 0 and '#guard_msgs' in lines[j]:
            if (all_guarded or key in guarded) and key not in skip:
                lines[i] = f'{m.group(1)}theorem {name}' + l[m.end():]
                guarded_named += 1; changed = True
            else:
                kept += 1
            continue
        if key in props:
            lines[i] = f'{m.group(1)}theorem {name}' + l[m.end():]
            theorems += 1
        else:
            lines[i] = f'{m.group(1)}noncomputable def {name}' + l[m.end():]
            defs += 1; need_option = True
        changed = True
    if changed:
        if need_option:
            last_imp = max(k for k, l in enumerate(lines) if re.match(r'^(public |meta |private )*import ', l))
            lines.insert(last_imp + 1, 'set_option linter.defProp false')
        f.write_text('\n'.join(lines)); files += 1
print(f'examples named: {theorems} as theorems, {defs} as definitions, {guarded_named} under #guard_msgs '
      f'as theorems, in {files} files; left as examples under #guard_msgs: {kept}')
