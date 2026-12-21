#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""The review guide lists every file of the package once, with the critical path apart.

The guide (`../docs/no-step-index-review-guide.md`) has one table per directory, under a heading
"### `Dir/` (n files, m lines)", with rows "| `File.lean` | lines | explanation |". The files at
the top of `NoStepIndex/` are the rows of a table under "### The root (n files, m lines)"
(`IProp.lean`) or "### The root, continued (…)" (`Core.lean`). The critical path is the files of
`Model/` and `ProgramLogic/` and `IProp.lean`; its tables are those of the section
"## 2. The critical path", and a ★ at the start of an explanation marks a file of the path that
carries a definition or a main theorem. The table of sizes has a row
"| part | where | files | lines | to read |" for each part of the package (PARTS below), for
what is off the path, for the package, and for the files marked ★.

This script reports
- a file of `NoStepIndex/` with no row or with several, a row with no file, and a row under the
  heading of a directory that is not its file's;
- a file of the path with a row outside the section of the path, a file off the path with a row
  inside it, and a ★ off the path;
- a row listed before a file that its file imports, except a file of `Prelude/`, which is below
  the path and listed after it;
- a row whose explanation has more than two sentences (a sentence ends at `.`, `!` or `?` before
  a space and a character that is not a lowercase letter or a digit, outside code spans);
- a number of lines, a total in a heading or a size that differs from the tree.
With `--fix` it rewrites the numbers, then checks again: what it cannot repair still fails.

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
PATH_SECTION = "## 2. The critical path"


def on_path(f):
    return f.startswith(("Model/", "ProgramLogic/")) or f == "IProp.lean"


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
PARTS = {
    "**the critical path**": on_path,
    "facts about Iris-Lean": lambda f: f.startswith("Prelude/"),
    "notation and the proof mode": lambda f: f.startswith("ProofMode/"),
    "extensions of the theory": lambda f: f.startswith("Extensions/"),
    "libraries on the theory": lambda f: f.startswith("Lib/"),
    "HeapLang and the interface":
        lambda f: f.startswith("HeapLang/") and not f.startswith("HeapLang/Lib/"),
    "verified libraries": lambda f: f.startswith("HeapLang/Lib/"),
    "the umbrella": lambda f: f == "Core.lean",
    "case studies": lambda f: f.startswith("Examples/"),
    "tests": lambda f: f.startswith("Tests/"),
    "limits": lambda f: f.startswith("Limits/"),
    "off the path": lambda f: not on_path(f),
    "the package": lambda f: True,
}
size = re.compile(r"^\| (" + "|".join(re.escape(p) for p in list(PARTS) + ["marked ★"])
                  + r") \|([^|]*)\| (\d+) \| (\d+) \|([^|]*)\|$")
out, seen, starred, sizes, problems = [], {}, set(), {}, 0
directory, head_at, rows, in_path = None, None, [], False


def report(msg):
    global problems
    problems += 1
    print(msg)


def sentences(cell):
    """The number of sentences of the explanation `cell`, its code spans masked."""
    text = code.sub("C", cell).strip()
    return len([s for s in sentence_break.split(text) if s])


def close():
    """Check the totals of the group that ends here."""
    if directory is None:
        return
    n, m = len(rows), sum(lines_of.get(f, 0) for f in rows)
    h = heading.match(out[head_at])
    if (int(h.group(3)), int(h.group(4))) != (n, m):
        name = (f"`{directory}/`" if directory else "The root") + (h.group(2) or "")
        report(f"{name}: the heading says {h.group(3)} files, {h.group(4)} lines; "
               f"the rows give {n} files, {m} lines")
        out[head_at] = f"### {name} ({n} file{'s' if n != 1 else ''}, {m} lines)"


for line in guide.read_text().split("\n"):
    h = heading.match(line)
    if h:
        close()
        directory, head_at, rows = h.group(1) or "", len(out), []
    elif line.startswith("## "):
        close()
        directory, in_path = None, line.strip() == PATH_SECTION
    elif size.match(line):
        sizes[size.match(line).group(1)] = len(out)
    elif directory is not None:
        r = row.match(line)
        if r:
            f = f"{directory}/{r.group(1)}" if directory else r.group(1)
            if f not in lines_of:
                report(f"{f}: listed in the guide, not a file")
            else:
                if "/" in r.group(1):
                    report(f"{f}: listed under the heading of `{directory}/`, not of its directory")
                if on_path(f) != in_path:
                    report(f"{f}: " + ("a file of the path, listed outside its section"
                                       if on_path(f) else
                                       "a file off the path, listed in the section of the path"))
                for g in imports_of[f]:
                    if g not in seen and not (on_path(f) and g.startswith("Prelude/")):
                        report(f"{f}: listed before {g}, which it imports")
                rows.append(f)
                n = sentences(line[r.end():].rstrip().removesuffix("|"))
                if n > 2:
                    report(f"{f}: the row has {n} sentences, more than two")
                if r.group(3):
                    starred.add(f)
                    if not on_path(f):
                        report(f"{f}: marked ★, and off the path")
                if int(r.group(2)) != lines_of[f]:
                    report(f"{f}: the guide says {r.group(2)} lines, the file has {lines_of[f]}")
                    line = line.replace(f"| {r.group(2)} |", f"| {lines_of[f]} |", 1)
            seen[f] = seen.get(f, 0) + 1
    out.append(line)
close()

for f in sorted(lines_of):
    if seen.get(f, 0) != 1:
        report(f"{f}: listed {seen.get(f, 0)} times in the guide")

groups = {part: [f for f in lines_of if keep(f)] for part, keep in PARTS.items()}
groups["marked ★"] = sorted(starred)
for part, files in groups.items():
    if part not in sizes:
        report(f"the table of sizes has no row `{part}`")
        continue
    m = size.match(out[sizes[part]])
    want = (f"| {part} |{m.group(2)}| {len(files)} | {sum(lines_of[f] for f in files)} |"
            f"{m.group(5)}|")
    if out[sizes[part]] != want:
        report(f"the table of sizes says {m.group(3)} files, {m.group(4)} lines for `{part}`; "
               f"the tree gives {len(files)} files, {sum(lines_of[f] for f in files)} lines")
        out[sizes[part]] = want

if fix and problems:
    guide.write_text("\n".join(out))
    print("review guide: numbers rewritten; checking again", flush=True)
    sys.exit(subprocess.run([sys.executable, sys.argv[0]]).returncode)
path = groups["**the critical path**"]
print(f"review guide: {len(lines_of)} files, {sum(lines_of.values())} lines; the critical path "
      f"{len(path)} files, {sum(lines_of[f] for f in path)} lines; "
      + ("ok" if problems == 0 else f"{problems} differences"))
sys.exit(0 if problems == 0 else 1)
