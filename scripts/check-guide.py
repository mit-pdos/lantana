#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Check that the file map `docs/review-guide.md` lists every Lean file of Lantana once, with its
number of lines.

The map, which `scripts/gen-guide.py` writes, has tables of rows "| `File.lean` | lines | … |".
A row names a file of the directory of the heading above it ("### `Lantana/Trace/` (…)"), or of
the repository root under a heading with no directory. A heading "(n files, m lines)" counts the
rows up to the next heading of its level or above. Hand-written text between `<!-- prose -->` and
`<!-- end prose -->` is not read. The script reports a Lean file of `Lantana.lean`, `Lantana/`,
`LantanaTest.lean` or `LantanaTest/` with no row or with several, a row with no file, and a
number of lines or a total in a heading that differs from the tree.

Usage: python3 scripts/check-guide.py   (after a change, python3 scripts/gen-guide.py rewrites
the map)
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
GUIDE = ROOT / "docs" / "review-guide.md"

lines_of = {}
for lib in ("Lantana", "LantanaTest"):
    for p in [ROOT / (lib + ".lean")] + sorted((ROOT / lib).rglob("*.lean")):
        with open(p, encoding="utf-8") as fh:
            lines_of[p.relative_to(ROOT).as_posix()] = sum(1 for _ in fh)

HEADING = re.compile(r"^(#{1,6}) (.*?)(?: \((\d+) files?, (\d+) lines\))?$")
DIRECTORY = re.compile(r"`((?:[\w.-]+/)+)`")
ROW = re.compile(r"^\| `([^`]+\.lean)` \| (\d+) \|")
problems, seen = 0, {}
open_headings = []  # [level, text, files, lines, rows] of the headings that count rows


def report(message):
    global problems
    problems += 1
    print(message)


def close(level):
    """Check the totals of the counting headings of `level` and below, which end here."""
    while open_headings and open_headings[-1][0] >= level:
        _, text, n, m, rows = open_headings.pop()
        got = (len(rows), sum(lines_of.get(f, 0) for f in rows))
        if (n, m) != got:
            report(f"heading {text}: says {n} files, {m} lines; its rows give {got[0]} files, "
                   f"{got[1]} lines")


directory, in_prose = "", False
for line in GUIDE.read_text(encoding="utf-8").split("\n"):
    if line.strip() == "<!-- prose -->":
        in_prose = True
    if in_prose:
        in_prose = line.strip() != "<!-- end prose -->"
        continue
    h = HEADING.match(line)
    if h:
        level = len(h.group(1))
        close(level)
        d = DIRECTORY.search(h.group(2))
        directory = d.group(1) if d else ""
        if h.group(3):
            open_headings.append([level, h.group(2), int(h.group(3)), int(h.group(4)), []])
        continue
    r = ROW.match(line)
    if r:
        f = directory + r.group(1)
        seen[f] = seen.get(f, 0) + 1
        for heading in open_headings:
            heading[4].append(f)
        if f not in lines_of:
            report(f"{f}: listed in the guide, not a file")
        elif int(r.group(2)) != lines_of[f]:
            report(f"{f}: the guide says {r.group(2)} lines, the file has {lines_of[f]}")
close(1)

for f in sorted(lines_of):
    if seen.get(f, 0) != 1:
        report(f"{f}: listed {seen.get(f, 0)} times in the guide")

print(f"review guide: {len(lines_of)} files, {sum(lines_of.values())} lines; "
      + ("ok" if problems == 0
         else f"{problems} differences (python3 scripts/gen-guide.py rewrites the guide)"))
sys.exit(0 if problems == 0 else 1)
