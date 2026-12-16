#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Write the file map `docs/review-guide.md`.

The map lists every Lean file of the library (`Lantana.lean`, `Lantana/`) and of its tests
(`LantanaTest.lean`, `LantanaTest/`) once, with its number of lines and the title of its module
docstring: the heading of its `/-! … -/`, or the first sentence of a docstring that has no
heading. The files are grouped in parts: the layers and the two languages of the library, in the
order of `scripts/check-imports.sh` and with its assignment of modules to layers, then the tests,
then the two root modules. In a part, one table holds the files of one directory. A directory
comes after the directories it imports from; directories that import from each other come in
the order of their first files. In a table the files come by the length of their longest chain of
imports, then by name. Each heading gives the number of files and lines below it.

Text between a line `<!-- prose -->` and a line `<!-- end prose -->` is written by hand, and the
script keeps it under the heading it follows (the title, a part or a directory). When that
heading is gone the script writes nothing and names the text, to be moved by hand.

Usage: python3 scripts/gen-guide.py   (scripts/check-guide.py checks the result)
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
GUIDE = ROOT / "docs" / "review-guide.md"
LIBRARIES = ("Lantana", "LantanaTest")
PROSE, END_PROSE = "<!-- prose -->", "<!-- end prose -->"
TITLE = "# Review guide: the files of Lantana"
INTRO = """Every Lean file of `Lantana/` and `LantanaTest/` once, with its length in lines and what
it contains: the heading of its module docstring, or the docstring's first sentence. The files
are grouped by part (the layers and the languages of the library in the order of
`scripts/check-imports.sh`, then the tests and the two root modules) and by directory, in the
order of their imports; a row names a file of the directory of its heading.
`scripts/gen-guide.py` writes the tables and `scripts/check-guide.py` checks them. Text between
`<!-- prose -->` and `<!-- end prose -->` is written by hand, and the generator keeps it."""


def lean_files():
    """The Lean files of the two libraries, relative to the repository root."""
    out = []
    for lib in LIBRARIES:
        out.append(pathlib.Path(lib + ".lean"))
        out += sorted(p.relative_to(ROOT) for p in (ROOT / lib).rglob("*.lean"))
    return out


def module(path):
    return ".".join(path.with_suffix("").parts)


def strip_comments(text):
    """`text` without its comments (`--` to the end of the line, nested `/- -/`)."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth == 0 and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i] if depth == 0 or text[i] == "\n" else " ")
            i += 1
    return "".join(out)


def imports(text):
    """The modules imported by the header of a Lean source."""
    toks, out, i = strip_comments(text).split(), [], 0
    if toks[:1] in (["module"], ["prelude"]):
        i = 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in ("public", "private", "meta"):
            j += 1
        if j >= len(toks) or toks[j] != "import":
            break
        j += 1
        if toks[j:j + 1] == ["all"]:
            j += 1
        while j < len(toks) and re.fullmatch(r"[A-Z][\w'.]*", toks[j]):
            out.append(toks[j])
            j += 1
        i = j
    return out


NO_DOCSTRING = "(no module docstring)"


def contents(text):
    """What a file contains, from its module docstring: the heading that opens it, else its first
    sentence; and whether it opens with a heading."""
    m = re.search(r"/-!(.*?)-/", text, re.S)
    if not m:
        return NO_DOCSTRING, False
    body = m.group(1).strip()
    h = re.match(r"#+\s+(.+?)\s*$", body.split("\n")[0])
    if h:
        line = h.group(1)
    else:
        para = " ".join(body.split("\n\n")[0].split())
        s = re.search(r"[.:](?:\s|$)", para)
        line = para[:s.start()] if s else para
    return line.replace("|", "\\|"), bool(h)


def layers():
    """The parts of the library in order, the arrays `layers` and `languages` of
    `scripts/check-imports.sh`, and the source of its function `comp_of`, which gives the part
    of a module."""
    script = (ROOT / "scripts" / "check-imports.sh").read_text(encoding="utf-8")
    arrays = {k: re.search(rf"^{k}=\(([^)]*)\)", script, re.M).group(1).split()
              for k in ("layers", "languages")}
    comp_of = re.search(r"^comp_of\(\) \{.*?^\}", script, re.M | re.S).group(0)
    return arrays["layers"] + arrays["languages"], comp_of


def assign(mods, comp_of):
    """The part of each module, by the function `comp_of` of `scripts/check-imports.sh`."""
    out = subprocess.run(["bash", "-c", comp_of + '\nwhile read -r m; do comp_of "$m"; done'],
                         input="\n".join(mods) + "\n", capture_output=True, text=True,
                         check=True).stdout.split("\n")
    return dict(zip(mods, out))


def depths(imps):
    """The length of the longest chain of imports from each module to a module of the tree."""
    memo = {}

    def depth(m):
        if m not in memo:
            memo[m] = 1 + max((depth(i) for i in imps[m] if i in imps), default=-1)
        return memo[m]
    return {m: depth(m) for m in imps}


def ordered_dirs(files, imps, depth):
    """The directories of `files` (a part), each after those it imports from, but that a
    directory comes before its subdirectories (whose entry module it may hold); directories
    that import from each other (a strongly connected component), and the directories that are
    ready together, come by the depth of their first file, then by name."""
    dir_of = {module(f): f.parent.as_posix() + "/" for f in files}
    dirs = sorted(set(dir_of.values()))
    key = {d: (min(depth[m] for m in dir_of if dir_of[m] == d), d) for d in dirs}
    before = {d: set() for d in dirs}
    for m, d in dir_of.items():
        before[d] |= {dir_of[i] for i in imps[m] if i in dir_of and not dir_of[i].startswith(d)}
    # Tarjan's strongly connected components
    index, low, stack, on, comps = {}, {}, [], set(), []

    def visit(d):
        index[d] = low[d] = len(index)
        stack.append(d)
        on.add(d)
        for e in sorted(before[d]):
            if e not in index:
                visit(e)
                low[d] = min(low[d], low[e])
            elif e in on:
                low[d] = min(low[d], index[e])
        if low[d] == index[d]:
            comp = []
            while True:
                e = stack.pop()
                on.discard(e)
                comp.append(e)
                if e == d:
                    break
            comps.append(sorted(comp, key=key.get))
    for d in dirs:
        if d not in index:
            visit(d)
    comp_of = {d: i for i, c in enumerate(comps) for d in c}
    needs = {i: {comp_of[e] for d in c for e in before[d]} - {i} for i, c in enumerate(comps)}
    out, done = [], set()
    while len(done) < len(comps):
        ready = [i for i in needs if i not in done and needs[i] <= done]
        i = min(ready, key=lambda i: key[comps[i][0]])
        done.add(i)
        out += comps[i]
    return out


def counts(files, lines):
    n, m = len(files), sum(lines[f] for f in files)
    return f"({n} file{'' if n == 1 else 's'}, {m} lines)"


def table(files, lines, desc, base):
    out = ["| File | Lines | Contents |", "|---|--:|---|"]
    for f in files:
        out.append(f"| `{f.relative_to(base).as_posix()}` | {lines[f]} | {desc[f]} |")
    return out


def old_prose():
    """The hand-written blocks of the present guide, by the heading they follow."""
    blocks, heading, part = {}, "title", None
    if not GUIDE.exists():
        return blocks
    lines = GUIDE.read_text(encoding="utf-8").split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        h = re.match(r"^(#{2,3}) (.*?)(?: \(\d+ files?, \d+ lines\))?$", line)
        if line.strip() == PROSE:
            j = i
            while j < len(lines) and lines[j].strip() != END_PROSE:
                j += 1
            blocks.setdefault(heading, []).append(lines[i:j + 1])
            i = j + 1
            continue
        if h and len(h.group(1)) == 2:
            part = heading = h.group(2)
        elif h:
            heading = f"{part} / {h.group(2)}"
        i += 1
    return blocks


def main():
    files = lean_files()
    text = {f: (ROOT / f).read_text(encoding="utf-8") for f in files}
    lines = {f: text[f].count("\n") + (not text[f].endswith("\n") and text[f] != "")
             for f in files}
    desc, titled = {}, {}
    for f in files:
        desc[f], titled[f] = contents(text[f])
    imps = {module(f): imports(text[f]) for f in files}
    depth = depths(imps)
    order, comp_of = layers()
    lib = [f for f in files if f.parts[0] == "Lantana"]
    part = assign([module(f) for f in lib], comp_of)
    unknown = sorted(module(f) for f in lib if part[module(f)] not in order)
    if unknown:
        sys.exit("gen-guide: modules in no layer of scripts/check-imports.sh: "
                 + ", ".join(unknown))
    parts = [(f"`{p}`", [f for f in lib if part[module(f)] == p]) for p in order]
    parts.append(("`LantanaTest`", [f for f in files if f.parts[0] == "LantanaTest"]))
    roots = [f for f in files if len(f.parts) == 1]

    prose, used = old_prose(), set()

    def keep(heading):
        used.add(heading)
        return [line for block in prose.get(heading, []) for line in block + [""]]

    out = [TITLE, "", INTRO, ""] + keep("title")
    for name, members in parts:
        if not members:
            continue
        out += [f"## {name} {counts(members, lines)}", ""] + keep(name)
        for d in ordered_dirs(members, imps, depth):
            in_dir = sorted((f for f in members if f.parent.as_posix() + "/" == d),
                            key=lambda f: (depth[module(f)], f.name))
            heading = f"`{d}`"
            out += [f"### {heading} {counts(in_dir, lines)}", ""] + keep(f"{name} / {heading}")
            out += table(in_dir, lines, desc, pathlib.Path(d)) + [""]
    out += [f"## The roots {counts(roots, lines)}", ""] + keep("The roots")
    out += table(roots, lines, desc, pathlib.Path(".")) + [""]

    lost = sorted(set(prose) - used)
    if lost:
        for heading in lost:
            print(f"gen-guide: hand-written text under the heading {heading}, which is gone; "
                  "move it under another heading", file=sys.stderr)
        sys.exit(1)
    GUIDE.write_text("\n".join(out).rstrip("\n") + "\n", encoding="utf-8")
    missing = [f for f in files if desc[f] == NO_DOCSTRING]
    untitled = [f for f in files if not titled[f] and f not in missing]
    print(f"gen-guide: {GUIDE.relative_to(ROOT)}: {len(files)} files, {sum(lines.values())} "
          f"lines; {len(missing)} without a module docstring, {len(untitled)} whose docstring "
          "has no heading")


if __name__ == "__main__":
    main()
