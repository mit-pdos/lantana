#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""The review guide lists every file of the package once, with its number of lines.

The guide (`../docs/no-step-index-review-guide.md`) has one table per directory, under a heading
"### `Dir/` (n files, m lines)", with rows "| `File.lean` | lines | brief |". The files at the top
of `NoStepIndex/` (`Theory.lean`) are the rows of a table under the heading
"### The root (n files, m lines)". This script reports a file of `NoStepIndex/` with no row or with
several, a row with no file, and a number of lines or a total in a heading that differs from the
tree. With `--fix` it rewrites the numbers, then checks again: what it
cannot repair (a file without a row, a row without a file) still fails.

Usage, from the package directory: python3 scripts/check-guide.py [--fix]
"""
import pathlib
import re
import subprocess
import sys

fix = "--fix" in sys.argv
pkg = pathlib.Path(__file__).resolve().parent.parent
src = pkg / "NoStepIndex"
guide = pkg.parent / "docs" / "no-step-index-review-guide.md"

lines_of = {}
for p in src.rglob("*.lean"):
    with open(p) as fh:
        lines_of[p.relative_to(src).as_posix()] = sum(1 for _ in fh)

heading = re.compile(r"^### (?:`([\w/]+)/`|The root) \((\d+) files?, (\d+) lines\)$")
row = re.compile(r"^\| `([\w/]+\.lean)` \| (\d+) \|")
out, seen, problems = [], {}, 0
directory, head_at, rows = None, None, []


def close():
    """Check the totals of the directory that ends here."""
    global problems
    if directory is None:
        return
    n, m = len(rows), sum(lines_of.get(f, 0) for f in rows)
    h = heading.match(out[head_at])
    if (int(h.group(2)), int(h.group(3))) != (n, m):
        problems += 1
        name = f"`{directory}/`" if directory else "The root"
        print(f"{name}: the heading says {h.group(2)} files, {h.group(3)} lines; "
              f"the rows give {n} files, {m} lines")
        out[head_at] = f"### {name} ({n} file{'s' if n != 1 else ''}, {m} lines)"


for line in guide.read_text().split("\n"):
    h = heading.match(line)
    if h:
        close()
        directory, head_at, rows = h.group(1) or "", len(out), []
    elif line.startswith("## "):
        close()
        directory = None
    elif directory is not None:
        r = row.match(line)
        if r:
            f = f"{directory}/{r.group(1)}" if directory else r.group(1)
            seen[f] = seen.get(f, 0) + 1
            if f not in lines_of:
                problems += 1
                print(f"{f}: listed in the guide, not a file")
            else:
                rows.append(f)
                if int(r.group(2)) != lines_of[f]:
                    problems += 1
                    print(f"{f}: the guide says {r.group(2)} lines, the file has {lines_of[f]}")
                    line = line.replace(f"| {r.group(2)} |", f"| {lines_of[f]} |", 1)
    out.append(line)
close()

for f in sorted(lines_of):
    if seen.get(f, 0) != 1:
        problems += 1
        print(f"{f}: listed {seen.get(f, 0)} times in the guide")

if fix and problems:
    guide.write_text("\n".join(out))
    print("review guide: line counts rewritten; checking again", flush=True)
    sys.exit(subprocess.run([sys.executable, sys.argv[0]]).returncode)
print(f"review guide: {len(lines_of)} files, {sum(lines_of.values())} lines; "
      + ("ok" if problems == 0 else f"{problems} differences"))
sys.exit(0 if problems == 0 else 1)
