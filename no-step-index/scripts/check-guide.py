#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""The review guide lists every file of the package once, bottom-up, with its number of lines.

The guide (`../docs/no-step-index-review-guide.md`) has one table per group of files, under a
heading "### `Dir/` (n files, m lines)", with rows "| `File.lean` | lines | explanation |", where a
★ at the start of the explanation marks a file that carries the design. A directory whose files
do not all fit in one place of the order has a second heading, "### `Dir/`, continued (…)". The
files at the top of `NoStepIndex/` (`IProp.lean`, `Core.lean`) are the rows of a table under the
heading "### The root (n files, m lines)" or "### The root, continued (…)". The table of sizes
has a row "| part | files | lines |" for each part of the package: "the core" (every file outside
`Examples/`, `Tests/` and `Limits/`), "the case studies" (`Examples/`), "the tests" (`Tests/`),
"the limits" (`Limits/`), "the package" (every file), and "marked ★".

This script reports a file of `NoStepIndex/` with no row or with several, a row with no file, a
row listed before a file that its file imports, a row whose explanation has more than two
sentences, and a number of lines, a total in a heading or a size that differs from the tree. A
sentence ends at `.`, `!` or `?` before a space and a character that is not a lowercase letter or
a digit, outside code spans. With `--fix` it rewrites the numbers, then checks again: what it
cannot repair (a file without a row, a row without a file, the order, a long row) still fails.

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

lines_of, imports_of = {}, {}
for p in src.rglob("*.lean"):
    text = p.read_text()
    name = p.relative_to(src).as_posix()
    lines_of[name] = len(text.splitlines())
    imports_of[name] = [m.replace(".", "/") + ".lean"
                        for m in re.findall(r"^public import NoStepIndex\.(\S+)", text, re.M)]

heading = re.compile(
    r"^### (?:`([\w/]+)/`|The root)(, continued)? \((\d+) files?, (\d+) lines\)$")
row = re.compile(r"^\| `([\w/]+\.lean)` \| (\d+) \| (★ )?")
code = re.compile(r"`[^`]*`")
sentence_break = re.compile(r"(?<=[.!?])\s+(?=[^\sa-z0-9])")
parts = {
    "the core": lambda f: not f.startswith(("Examples/", "Tests/", "Limits/")),
    "the case studies": lambda f: f.startswith("Examples/"),
    "the tests": lambda f: f.startswith("Tests/"),
    "the limits": lambda f: f.startswith("Limits/"),
    "the package": lambda f: True,
}
size = re.compile(r"^\| (" + "|".join(list(parts) + ["marked ★"]) + r") \| (\d+) \| (\d+) \|$")
out, seen, starred, sizes, problems = [], {}, set(), {}, 0
directory, head_at, rows = None, None, []


def sentences(cell):
    """The number of sentences of the explanation `cell`, its code spans masked."""
    text = code.sub("C", cell).strip()
    return len([s for s in sentence_break.split(text) if s])


def close():
    """Check the totals of the group that ends here."""
    global problems
    if directory is None:
        return
    n, m = len(rows), sum(lines_of.get(f, 0) for f in rows)
    h = heading.match(out[head_at])
    if (int(h.group(3)), int(h.group(4))) != (n, m):
        problems += 1
        name = (f"`{directory}/`" if directory else "The root") + (h.group(2) or "")
        print(f"{name}: the heading says {h.group(3)} files, {h.group(4)} lines; "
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
    elif size.match(line):
        sizes[size.match(line).group(1)] = len(out)
    elif directory is not None:
        r = row.match(line)
        if r:
            f = f"{directory}/{r.group(1)}" if directory else r.group(1)
            if f not in lines_of:
                problems += 1
                print(f"{f}: listed in the guide, not a file")
            else:
                for g in imports_of[f]:
                    if g not in seen:
                        problems += 1
                        print(f"{f}: listed before {g}, which it imports")
                rows.append(f)
                n = sentences(line[r.end():].rstrip().removesuffix("|"))
                if n > 2:
                    problems += 1
                    print(f"{f}: the row has {n} sentences, more than two")
                if r.group(3):
                    starred.add(f)
                if int(r.group(2)) != lines_of[f]:
                    problems += 1
                    print(f"{f}: the guide says {r.group(2)} lines, the file has {lines_of[f]}")
                    line = line.replace(f"| {r.group(2)} |", f"| {lines_of[f]} |", 1)
            seen[f] = seen.get(f, 0) + 1
    out.append(line)
close()

for f in sorted(lines_of):
    if seen.get(f, 0) != 1:
        problems += 1
        print(f"{f}: listed {seen.get(f, 0)} times in the guide")

groups = {part: [f for f in lines_of if keep(f)] for part, keep in parts.items()}
groups["marked ★"] = sorted(starred)
for part, files in groups.items():
    want = f"| {part} | {len(files)} | {sum(lines_of[f] for f in files)} |"
    if part not in sizes:
        problems += 1
        print(f"the table of sizes has no row `{part}`")
    elif out[sizes[part]] != want:
        problems += 1
        print(f"the table of sizes says `{out[sizes[part]]}`; the tree gives `{want}`")
        out[sizes[part]] = want

if fix and problems:
    guide.write_text("\n".join(out))
    print("review guide: numbers rewritten; checking again", flush=True)
    sys.exit(subprocess.run([sys.executable, sys.argv[0]]).returncode)
print(f"review guide: {len(lines_of)} files, {sum(lines_of.values())} lines; "
      + ("ok" if problems == 0 else f"{problems} differences"))
sys.exit(0 if problems == 0 else 1)
