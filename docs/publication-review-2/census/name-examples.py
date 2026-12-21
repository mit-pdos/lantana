#!/usr/bin/env python3
"""Give every `example` of a copy of the package a name, so that the kernel sees what it uses.
Usage: name-examples.py <copy of no-step-index>.  An `example` under `#guard_msgs` (possibly through
`set_option … in` / `open … in` lines) is left as it is: it pins messages, and a definition prints others."""
import re, pathlib, sys
root = pathlib.Path(sys.argv[1]) / 'NoStepIndex'
named = kept = files = 0
IN = re.compile(r'^\s*(set_option|open|omit|variable|include|universe)\b.*\bin\s*$')
for f in sorted(root.rglob('*.lean')):
    lines = f.read_text().split('\n')
    stem = re.sub(r'[^A-Za-z0-9]', '', f.stem)
    changed = False
    for i, l in enumerate(lines):
        m = re.match(r'^(\s*)example\b', l)
        if not m:
            continue
        j = i - 1
        while j >= 0 and (lines[j].strip() == '' or IN.match(lines[j])):
            j -= 1
        if j >= 0 and '#guard_msgs' in lines[j]:
            kept += 1
            continue
        lines[i] = f'{m.group(1)}noncomputable def ex_{stem}_L{i + 1}' + l[m.end():]
        named += 1; changed = True
    if changed:
        last_imp = max(k for k, l in enumerate(lines) if re.match(r'^(public |meta |private )*import ', l))
        lines.insert(last_imp + 1, 'set_option linter.defProp false')
        f.write_text('\n'.join(lines)); files += 1
print(f'examples named: {named} in {files} files; left as examples under #guard_msgs: {kept}')
