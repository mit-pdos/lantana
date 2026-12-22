#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""Check the paths, names and sections that `README.md`, the documents and the comments cite.

The documents are the Markdown files of `docs/` but the records (`docs/history/`) and the files
and directories of `docs/` that are not Lantana's (NOT_READ): the documents of the package
`no-step-index/`, which describe the package and some of which its own check reads, and those
whose name contains `cris`. The comments are those of the Lean files of `Lantana/`,
`LantanaTest/`, `scripts/` and the two root modules.

(a) Paths, in `README.md`, the documents and the comments. A path that starts with `Lantana/`,
    `LantanaTest/`, `docs/`, `scripts/` or `no-step-index/`, anywhere, names a file or a
    directory from the repository root; a backquoted path with an extension that starts
    otherwise (`HeapLang/Lib/Flag.lean`) names one from the root, from one of BASES or from the
    source root of a dependency, or is the end of a path of the tree; a backquoted file name
    (`Flag.lean`) is the name of a file of the tree. A path may name several files with braces
    (`ProgramLogic/Adequacy/{Step,Safety}.lean`) or a glob (`Model/Ghost/*.lean`), and
    `REV:path` names a file of the commit REV. A URL is not read, nor a path whose first
    component is a word in capitals, which stands for a directory (`OUTDIR/defs.txt`).
(b) Names, in `README.md` and the documents. A backquoted span that is an identifier, or that
    starts with one followed by arguments (`HasRank P r`, `Obl.*`), cites that identifier when it
    contains `_` or `.` or both a lowercase and an uppercase letter; one-word spans in one case
    (`inv`, `GF`, `LEAN_NUM_THREADS`) are not read, nor a projection of a one-letter variable
    (`x.1`, `C.iface`), a hypothesis (`hX`), a placeholder (`Foo`, `isFoo`), a fragment (`_gen`),
    a file name, or a cell of a table column headed by another development or by the tree before
    a change (FOREIGN_COLUMNS: the paper and its rules, Rocq, `Before`). The identifier names a
    declaration, a namespace or a module when its components are the last ones of such a name, or
    it is a syntax keyword (a tactic, a notation) or a sort.
    The names are those of the built tree: the declarations of `Lantana`, its tests and
    Iris-Lean (`scripts/naming/Dump.lean`, as `scripts/naming/lint.sh` runs it), those of
    `import NoStepIndex` with the core and the standard library
    (`no-step-index/scripts/AllNames.lean`), the modules of the tree, and, read off the sources
    of the tree (with `scripts/`), of its dependencies and of Lean, their declarations, modules
    and the keywords of their `syntax`, `macro`, `elab` and `notation` commands.
    `scripts/citations-allow.txt` lists the words that are no names, each with its reason: a
    word, or `X.` for every name whose first component is the variable `X`, optionally after the
    path of a file (`docs/file.md: `, `Lantana/File.lean: `) for that file only. With
    `--comments`, the names in the comments of the Lean files are checked too.
(c) Sections, in all three. `docs/X.md, §N` (also `` `docs/X.md`, §N and §M ``) names a section
    of X: a heading whose number is N (`## 3. …`, `### 3.1 …`).

Fenced code blocks of a document are not read. Each finding is printed as `file:line: kind: what`,
followed by the counts per file; the exit status is 1 if there is any.

Usage, from the repository root on a built tree:
  python3 scripts/check-citations.py [--comments] [FILE ...]
where the FILEs, if given, are the Markdown or Lean files to read instead of all of them.
"""
import fnmatch
import pathlib
import re
import subprocess
import sys
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parent.parent
# The files and directories of `docs/` that are not Lantana's, by their names there: the
# package's documents, and those whose name contains `cris`.
NOT_READ = ("two-foundations.md", "consistent-knowledge.md", "no-step-index-*",
            "total-correctness-calls*", "pred-carrier-experiment*", "*cris*")
PREFIXES = ("Lantana/", "LantanaTest/", "docs/", "scripts/", "no-step-index/")
BASES = ("Lantana", "LantanaTest", "no-step-index", "no-step-index/NoStepIndex", "docs", "scripts")
TREE = ("Lantana", "LantanaTest", "no-step-index", "docs", "scripts")
ALLOW = ROOT / "scripts" / "citations-allow.txt"

IDENT = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.(?:[^\W\d][\w'!?₀-₉]*|\d+))*")
# Spans that are no citation: a file name; a subscripted letter of mathematics (`C_R`); a
# projection of a one-letter variable (`x.1`, `C.iface`); a fragment of names (`_gen`); a
# hypothesis (`hX`); a placeholder (`Foo`, `isFoo`); a word in capitals (`LEAN_NUM_THREADS`).
NOT_CITATION = re.compile(r"\.(?:lean|v|md|py|sh|toml|json|txt)$|^[^\W\d_]'?_[^\W_]{1,2}$"
                          r"|^[^\W\d_][\d']*\.|^_|^h[A-Z][\w']*$|[Ff]oo|^[A-Z][A-Z\d_]*$")
# The header cells of the table columns that hold the names of another development, or of the
# tree before a change.
FOREIGN_COLUMNS = re.compile(
    r"^(?:paper|paper rule|rocq|rocq name|iris|in the paper|in rocq|before)$", re.I)
SORTS = {"Prop", "Type", "Sort"}
PATH = re.compile(r"(?<![\w/.\-:])((?:" + "|".join(re.escape(p) for p in PREFIXES)
                  + r")(?:[\w.\-*]|/|\{[\w.,\-]*\})*)")
AT_REV = re.compile(r"([0-9a-f]{7,40}[\^~\d]*):((?:[\w.\-]+/)*[\w.\-]+)")
REL_PATH = re.compile(r"(?:[\w.\-*]+|\{[\w.,\-]*\})(?:/(?:[\w.\-*]+|\{[\w.,\-]*\}))+")
FILE_EXT = re.compile(r"\.(?:lean|md|py|sh|toml|txt)$")
FILE_NAME = re.compile(r"[\w.\-]+\.(?:lean|md|py|sh|toml)")
# A path that starts with a word in capitals, which stands for a directory (`OUTDIR/…`).
PLACEHOLDER_DIR = re.compile(r"[A-Z][A-Z\d_]*/")
SECTION = re.compile(r"docs/((?:[\w\-]+/)*[\w\-]+\.md)`?(?:\]\([^)]*\))?,?\s*"
                     r"((?:§\d+(?:\.\d+)*(?:\s*(?:,|and|to|–|-)\s*)?)+)")
HEADING_NUMBER = re.compile(r"^#{2,6}\s+(\d+(?:\.\d+)*)\.?\s", re.M)
FENCE = re.compile(r"^[ \t]*```.*?^[ \t]*```[ \t]*$", re.S | re.M)
SYNTAX = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:scoped\s+|local\s+)?(?:syntax|macro|elab|notation"
                    r"|infix[lr]?|prefix|postfix|declare_syntax_cat)\b")
ATOM = re.compile(r"\"\s*([^\W\d][\w'!?]*)")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped"
    r"|public|meta)\s+)*(?:def|theorem|lemma|abbrev|instance|class(?:\s+inductive)?|structure"
    r"|inductive|opaque|axiom|alias)\s+(?:\(priority\s*:=[^)]*\)\s+)?([^\s:({\[⦃]+)")
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION_CMD = re.compile(r"^\s*(?:public\s+|noncomputable\s+|@\[[^\]]*\]\s*)*section\b")
END = re.compile(r"^\s*end\b")
CTOR = re.compile(r"^\s*\|\s*([^\W\d][\w'!?]*)")
FIELD = re.compile(r"^\s+([^\W\d][\w'!?]*)\s*(?:\{[^}]*\}\s*|\([^)]*\)\s*|\[[^\]]*\]\s*)*:")


def comments(text):
    """The comments of a Lean source, as (line, text) pairs."""
    out, i, n, line = [], 0, len(text), 1
    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
        elif c == '"':
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\":
                    i += 1
                elif text[i] == "\n":
                    line += 1
                i += 1
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append((line, text[i + 2:j]))
            i = j
        elif text.startswith("/-", i):
            start, depth, j = line, 1, i + 2
            while j < n and depth > 0:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append((start, text[i + 2:j - 2]))
            line += text.count("\n", i, j)
            i = j
        else:
            i += 1
    return out


def bodies(path):
    """The text that a file cites from, as (first line, text) pairs: the whole of a Markdown file
    with its fenced code blanked (the lines stay), the comments of a Lean file."""
    text = (ROOT / path).read_text(encoding="utf-8")
    if path.suffix == ".md":
        return [(1, FENCE.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), text))]
    return comments(text)


def spans(body):
    return re.finditer(r"`([^`]+)`", body)


def line_of(start, body, pos):
    return start + body.count("\n", 0, pos)


def expand(path):
    """The paths that braces name, recursively."""
    m = re.search(r"\{([^{}]*)\}", path)
    if not m:
        return [path]
    return [p for alt in m.group(1).split(",")
            for p in expand(path[:m.start()] + alt.strip() + path[m.end():])]


class Tree:
    """The files of the repository, for the paths."""

    def __init__(self):
        packages = ROOT / ".lake" / "packages"
        deps = [d for d in list(packages.glob("*")) + list(packages.glob("*/*")) if d.is_dir()
                and any((d / f).exists() for f in ("lakefile.toml", "lakefile.lean"))]
        self.deps = deps
        self.roots = [ROOT] + [ROOT / b for b in BASES] + deps + list(packages.glob("*"))
        self.files = [p.relative_to(ROOT).as_posix() for t in TREE for p in (ROOT / t).rglob("*")
                      if ".lake" not in p.parts]
        self.names = {pathlib.PurePath(f).name for f in self.files} | {
            p.name for p in ROOT.iterdir()}

    def exists_from(self, path, roots):
        for p in expand(path):
            if any(c in p for c in "*?["):
                ok = any(any(r.glob(p)) for r in roots)
            else:
                ok = any((r / p).exists() for r in roots)
            if not ok:
                return False
        return True

    def exists_relative(self, path):
        if self.exists_from(path, self.roots):
            return True
        return all(any(f == p or f.endswith("/" + p) for f in self.files) for p in expand(path))


def check_paths(path, tree):
    for start, body in bodies(path):
        for m in PATH.finditer(body):
            p = m.group(1).rstrip(".,")
            if not tree.exists_from(p, [ROOT]):
                yield line_of(start, body, m.start()), "path", p
        for m in spans(body):
            s = m.group(1).strip().removeprefix("./")
            if "://" in s or s.startswith(PREFIXES) or PLACEHOLDER_DIR.match(s):
                continue
            if AT_REV.fullmatch(s):
                if subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", s],
                                  capture_output=True).returncode != 0:
                    yield line_of(start, body, m.start()), "path", s
            elif REL_PATH.fullmatch(s) and FILE_EXT.search(s):
                if not tree.exists_relative(s):
                    yield line_of(start, body, m.start()), "path", s
            elif FILE_NAME.fullmatch(s) and s not in tree.names:
                yield line_of(start, body, m.start()), "path", s


def foreign_cells(body):
    """The spans of `body` that are cells of a table column of FOREIGN_COLUMNS."""
    out, foreign = [], set()
    pos = 0
    for line in body.split("\n"):
        cells = line.split("|")[1:-1] if line.lstrip().startswith("|") else None
        if cells is None:
            foreign = set()
        elif all(re.fullmatch(r"\s*:?-{2,}:?\s*", c) for c in cells):
            pass
        elif not foreign and any(FOREIGN_COLUMNS.match(c.strip()) for c in cells) and \
                not out_of_header(body, pos):
            foreign = {i for i, c in enumerate(cells) if FOREIGN_COLUMNS.match(c.strip())}
        else:
            at = pos + line.index("|") + 1
            for i, c in enumerate(cells):
                if i in foreign:
                    out.append((at, at + len(c)))
                at += len(c) + 1
        pos += len(line) + 1
    return out


def out_of_header(body, pos):
    """Whether the table line at `pos` follows another table line (so it is no header)."""
    before = body[:pos].rstrip("\n").rsplit("\n", 1)[-1]
    return before.lstrip().startswith("|")


def cited_names(path):
    """The identifiers that the backquoted spans of a file cite (see (b) of the header)."""
    for start, body in bodies(path):
        skip = foreign_cells(body) if path.suffix == ".md" else []
        for m in spans(body):
            if any(a <= m.start() < b for a, b in skip):
                continue
            s = m.group(1).strip()
            if s.endswith(".*"):
                s = s[:-2]
            head = s.split()[0] if s.split() else s
            if not IDENT.fullmatch(head) or NOT_CITATION.search(head):
                continue
            if "_" in head or "." in head or (re.search(r"[a-z]", head)
                                              and re.search(r"[A-Z]", head)):
                yield line_of(start, body, m.start()), head


def sources(roots):
    """Read off the Lean sources under each root: their declarations (approximately, with the
    namespaces around them), their modules (from the root), and the identifier-like atoms of
    their syntax commands."""
    names = set()
    for root in roots:
        for f in root.rglob("*.lean"):
            try:
                lines = f.read_text(encoding="utf-8").splitlines()
            except (UnicodeDecodeError, OSError):
                continue
            names.add(".".join(f.relative_to(root).with_suffix("").parts))
            stack, last, command = [], None, False
            for ln in lines:
                if m := NAMESPACE.match(ln):
                    stack.append(m.group(1).split("."))
                    names.add(".".join(p for s in stack for p in s))
                elif SECTION_CMD.match(ln):
                    stack.append([])
                elif END.match(ln):
                    if stack:
                        stack.pop()
                elif m := DECL.match(ln):
                    nm = m.group(1)
                    prefix = [] if nm.startswith("_root_.") else [p for s in stack for p in s]
                    last = ".".join(prefix + [nm.removeprefix("_root_.")])
                    names.add(last)
                elif last and (m := CTOR.match(ln) or FIELD.match(ln)):
                    names.add(last + "." + m.group(1))
                if SYNTAX.match(ln):
                    command = True
                elif not ln.startswith((" ", "\t")):
                    command = False
                if command:
                    names.update(ATOM.findall(ln))
    return names


def environment():
    """The names of the built tree, with their modules (see (b) of the header)."""
    mods = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                  for p in (ROOT / "LantanaTest").rglob("*.lean"))
    run = lambda args: subprocess.run(["lake", "env", "lean", "--run"] + args, cwd=ROOT,
                                      check=True, capture_output=True, text=True).stdout
    names, modules = set(), set()
    for ln in run(["scripts/naming/Dump.lean", "Lantana"] + mods).splitlines():
        cols = ln.split("\t")
        names.add(cols[0])
        modules.add(cols[2])
    for ln in run(["no-step-index/scripts/AllNames.lean"]).splitlines():
        cols = ln.split("\t")
        names.add(cols[0])
        modules.add(cols[1])
    for top in ("Lantana", "LantanaTest", "no-step-index/NoStepIndex"):
        base = (ROOT / top).parent
        for p in [(ROOT / top).with_suffix(".lean")] + list((ROOT / top).rglob("*.lean")):
            modules.add(".".join(p.relative_to(base).with_suffix("").parts))
    return names | modules


def known_suffixes(names, wanted):
    """The contiguous runs of components of `names` (so the end of every name and of every
    namespace) that end in a component of `wanted`."""
    out = set()
    for nm in names:
        parts = nm.split(".")
        for j, part in enumerate(parts):
            if part in wanted:
                for k in range(j + 1):
                    out.add(".".join(parts[k:j + 1]))
    return out


def sections(doc, cache={}):
    """The numbers of the headings of `docs/doc`, or None if there is no such document."""
    if doc not in cache:
        f = ROOT / "docs" / doc
        cache[doc] = set(HEADING_NUMBER.findall(f.read_text(encoding="utf-8"))) \
            if f.exists() else None
    return cache[doc]


def check_sections(path):
    for start, body in bodies(path):
        for m in SECTION.finditer(body):
            have = sections(m.group(1))
            if have is None:
                continue  # the path check reports the document
            for n in re.findall(r"§(\d+(?:\.\d+)*)", m.group(2)):
                if n not in have:
                    yield line_of(start, body, m.start()), "section", f"docs/{m.group(1)}, §{n}"


def allow_list():
    """The entries of `scripts/citations-allow.txt`, by the document they are for ("" for
    every document)."""
    out = {}
    for ln in ALLOW.read_text(encoding="utf-8").splitlines():
        entry = ln.split("#")[0].strip()
        if entry:
            scope, _, word = entry.rpartition(": ")
            out.setdefault(scope, set()).add(word.strip())
    return out


def documents():
    out = [pathlib.Path("README.md")]
    for top in sorted((ROOT / "docs").iterdir()):
        if top.name == "history" or any(fnmatch.fnmatch(top.name, p) for p in NOT_READ):
            continue
        files = sorted(top.rglob("*.md")) if top.is_dir() else [top] if top.suffix == ".md" else []
        out += [f.relative_to(ROOT) for f in files]
    return out


def lean_files():
    out = [pathlib.Path("Lantana.lean"), pathlib.Path("LantanaTest.lean")]
    for top in ("Lantana", "LantanaTest", "scripts"):
        out += sorted(p.relative_to(ROOT) for p in (ROOT / top).rglob("*.lean"))
    return out


def main():
    args = sys.argv[1:]
    in_comments = "--comments" in args
    args = [a for a in args if a != "--comments"]
    files = [pathlib.Path(a) for a in args] or documents() + lean_files()
    tree = Tree()
    findings = []
    for f in files:
        findings += [(f, *x) for x in check_paths(f, tree)]
        findings += [(f, *x) for x in check_sections(f)]
    named = [f for f in files if f.suffix == ".md" or in_comments]
    cited = [(f, line, s) for f in named for line, s in cited_names(f)]
    if cited:
        wanted = {s.lstrip(".").removeprefix("_root_.").split(".")[-1] for _, _, s in cited}
        sysroot = subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True,
                                 text=True).stdout.strip()
        roots = [ROOT / "Lantana", ROOT / "LantanaTest", ROOT / "no-step-index", ROOT / "scripts",
                 pathlib.Path(sysroot) / "src" / "lean"] + tree.deps
        known = known_suffixes(environment() | sources(roots), wanted) | SORTS
        allowed = allow_list()
        for f, line, s in cited:
            s0 = s.lstrip(".").removeprefix("_root_.")
            if s0 in known:
                continue
            words = allowed.get("", set()) | allowed.get(f.as_posix(), set())
            if s0 in words or s0.split(".")[0] + "." in words:
                continue
            findings.append((f, line, "name", s))
    for f, line, kind, what in sorted(findings, key=lambda x: (str(x[0]), x[1])):
        print(f"{f}:{line}: {kind}: {what}")
    counts = Counter((str(f), kind) for f, _, kind, _ in findings)
    for f in sorted({f for f, _ in counts}):
        print(f"  {f}: " + ", ".join(f"{counts[(f, k)]} {k}s" for k in ("path", "name", "section")
                                      if counts[(f, k)]), file=sys.stderr)
    print(f"citations: {len(findings)} not found in {len(files)} files", file=sys.stderr)
    sys.exit(1 if findings else 0)


if __name__ == "__main__":
    main()
