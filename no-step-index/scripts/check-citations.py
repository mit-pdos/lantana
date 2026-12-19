#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the citations of declarations and paths in the comments of the package NoStepIndex, or in
# documents.
#
# Every backquoted span of a comment (docstring, module docstring, block or line comment) of a
# Lean file of the package (NoStepIndex.lean and the files under NoStepIndex/), or of a Markdown
# file, that is one identifier containing `_` or `.` is looked up among
#   * the constants of `import NoStepIndex` (the package and the imported modules of its
#     dependencies), from `lake env lean --run scripts/AllNames.lean`;
#   * the declarations found in the sources of ../.lake/packages (dependencies' modules that the
#     package does not import);
#   * the syntax keywords of those sources and of the toolchain (tactics such as `hl_norm`);
#   * the modules of the package and of its dependencies, by their full names
#     (`Iris.Instances.Lib.Token`, the file Iris/Instances/Lib/Token.lean of a source root).
# A citation matches a declaration when its components are the last components of the
# declaration's name (so `Fits.mono` matches `NoStepIndex.Fits.mono`), or of a namespace. Spans
# that are no citation, such as file names and `x.1`, are skipped (NOT_CITATION). A citation that
# matches nothing is printed, as `file:line: name`.
#
# A backquoted span that is a path (it contains `/`, or ends in the extension of a file) names a
# file or a directory: relative to NoStepIndex/, to the package, to the repository or to the source
# root of a dependency; a path with a directory may also be the end of a path under NoStepIndex/
# (`Formula/Client.lean`), and a file name alone the name of a file under NoStepIndex/, scripts/
# or ../docs/. A Rocq source (`.v`) and a path of another repository (EXTERNAL) are skipped. A path
# that names nothing is printed in the same way. Fenced code blocks are not read. The exit status
# is 1 when anything is printed.
#
# Usage, from the package directory, on a built tree:
#   python3 scripts/check-citations.py [--names FILE] [PATH ...]
# where FILE is a saved output of scripts/AllNames.lean (otherwise it is run), and the PATHs, if
# given, are the files to check in place of the Lean files of the package (a Markdown file is
# checked whole).
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path("NoStepIndex")
PACKAGES = pathlib.Path("../.lake/packages")
# The source roots of the dependencies: every directory of ../.lake/packages, or of one of them,
# that holds a lakefile.
DEP_ROOTS = sorted(d for d in list(PACKAGES.glob("*")) + list(PACKAGES.glob("*/*")) if d.is_dir()
                   and any((d / f).exists() for f in ("lakefile.toml", "lakefile.lean")))
# Paths are resolved from these directories, in this order.
PATH_ROOTS = [ROOT, pathlib.Path("."), pathlib.Path("..")] + DEP_ROOTS
# Paths of other repositories, cited with their URL: CRIS-lean (see the repository's NOTICE).
EXTERNAL = ("CRIS/",)

IDENT = re.compile(r"\.?[^\W\d][\w'!?]*(?:\.(?:[^\W\d][\w'!?]*|\d+))*")
# Spans that are no citation: a file name; a subscripted letter of mathematics (`C_R`, `e_n`); a
# projection of a local variable (`x.1`, `C.relative`, `C'.spec`); a fragment of names (`_sub`).
NOT_CITATION = re.compile(r"\.(?:lean|v|md|py|sh|toml|json|olean|ilean)$|^[^\W\d_]'?_[^\W_]{1,2}$"
                          r"|^[^\W\d_][\d']*\.|^_")
PATH = re.compile(r"[\w.\-]+(?:/[\w.\-]+)*/?")
FILE = re.compile(r"\.(?:lean|v|md|py|sh|toml|json|txt|zip)$")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|meta|noncomputable|partial|unsafe"
    r"|nonrec|scoped)\s+)*(?:def|theorem|lemma|abbrev|instance|class(?:\s+inductive)?|structure"
    r"|inductive|opaque|axiom|alias)\s+([^\s:({\[⦃]+)")
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable|meta)\s+)*"
                     r"section\b")
END = re.compile(r"^\s*end\b(?:\s+(\S+))?")
CTOR = re.compile(r"^\s*\|\s*([^\W\d][\w'!?]*)")
FIELD = re.compile(r"^\s+([^\W\d][\w'!?]*)\s*(?:\{[^}]*\}\s*|\([^)]*\)\s*|\[[^\]]*\]\s*)*:")
KEYWORD = re.compile(r"\"([^\W\d][\w'!?]*)\"")
SYNTAX_LINE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:scoped\s+|local\s+)?"
                         r"(?:syntax|macro|elab|notation|infix[lr]?|prefix|postfix"
                         r"|declare_syntax_cat|register_option|register_simp_attr"
                         r"|register_builtin_option)\b")


def comments(text):
    """The comments of a Lean source, as (line, text) pairs."""
    out = []
    i, n, line = 0, len(text), 1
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


FENCE = re.compile(r"^[ \t]*```.*?^[ \t]*```[ \t]*$", re.S | re.M)


def spans(body):
    """The backquoted spans of a text. A fenced code block is code, not citations: it is blanked
    first (the lines stay), so that its backquotes do not pair with those of the text."""
    return re.finditer(r"`([^`]+)`", FENCE.sub(lambda m: re.sub(r"[^\n]", " ", m.group(0)), body))


def citations(path):
    """The backquoted identifiers with `_` or `.` in the comments of a Lean file, or in the whole
    of a Markdown file."""
    text = path.read_text(encoding="utf-8")
    for start, body in [(1, text)] if path.suffix == ".md" else comments(text):
        for m in spans(body):
            s = m.group(1)
            if IDENT.fullmatch(s) and ("_" in s or "." in s) and not NOT_CITATION.search(s):
                yield start + body.count("\n", 0, m.start()), s


def paths(path):
    """The backquoted paths in the comments of a Lean file, or in the whole of a Markdown file."""
    text = path.read_text(encoding="utf-8")
    for start, body in [(1, text)] if path.suffix == ".md" else comments(text):
        for m in spans(body):
            s = m.group(1)
            if PATH.fullmatch(s) and ("/" in s or FILE.search(s)) and not s.endswith(".v") \
                    and not s.startswith(EXTERNAL):
                yield start + body.count("\n", 0, m.start()), s


def path_exists(s, own_files, file_names):
    """Whether a backquoted path names a file or a directory (see the header)."""
    s = s.removeprefix("./")
    if "/" not in s:
        return s in file_names
    if any((r / s).exists() for r in PATH_ROOTS):
        return True
    return any(f == s.rstrip("/") or f.endswith("/" + s.rstrip("/")) for f in own_files)


def source_decls(paths):
    """Declaration names (approximate, with their namespaces) and syntax keywords of sources."""
    names, keywords = set(), set()
    for root in paths:
        if not root.exists():
            continue
        for f in root.rglob("*.lean"):
            stack, last = [], None
            try:
                lines = f.read_text(encoding="utf-8").splitlines()
            except (UnicodeDecodeError, OSError):
                continue
            for ln in lines:
                if m := NAMESPACE.match(ln):
                    stack.append(m.group(1).split("."))
                    names.add(".".join(p for s in stack for p in s))
                elif SECTION.match(ln):
                    stack.append([])
                elif m := END.match(ln):
                    if stack and not ln.strip().startswith("end_"):
                        stack.pop()
                elif m := DECL.match(ln):
                    nm = m.group(1)
                    prefix = [] if nm.startswith("_root_.") else [p for s in stack for p in s]
                    last = ".".join(prefix + [nm.removeprefix("_root_.")])
                    names.add(last)
                elif last and (m := CTOR.match(ln) or FIELD.match(ln)):
                    names.add(last + "." + m.group(1))
                if SYNTAX_LINE.match(ln):
                    keywords.update(KEYWORD.findall(ln))
    return names, keywords


def modules(root, files):
    """The full names of the modules `files` under the source root `root`:
    Iris/Instances/Lib/Token.lean is `Iris.Instances.Lib.Token`."""
    return {".".join(f.relative_to(root).with_suffix("").parts) for f in files}


def segments(names):
    """Every final segment, by components, of every name and of every namespace that contains
    one (a citation may name a namespace)."""
    out = set()
    for nm in names:
        parts = nm.split(".")
        for j in range(1, len(parts) + 1):
            for k in range(j):
                out.add(".".join(parts[k:j]))
    return out


def main():
    args = sys.argv[1:]
    if args[:1] == ["--names"]:
        dump = pathlib.Path(args[1]).read_text(encoding="utf-8")
        args = args[2:]
    else:
        dump = subprocess.run(["lake", "env", "lean", "--run", "scripts/AllNames.lean"],
                              check=True, capture_output=True, text=True).stdout
    env = {ln.split("\t")[0] for ln in dump.splitlines() if ln}
    pkg, pkg_kw = source_decls([PACKAGES])
    sysroot = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True).stdout
    _, core_kw = source_decls([pathlib.Path(sysroot.strip()) / "src" / "lean"])
    own, own_kw = source_decls([ROOT, pathlib.Path("../docs/total-correctness-calls")])
    known = segments(env | pkg | own) | pkg_kw | core_kw | own_kw
    known |= modules(pathlib.Path("."), [ROOT.with_suffix(".lean"), *ROOT.rglob("*.lean")])
    for r in DEP_ROOTS:
        known |= modules(r, r.rglob("*.lean"))
    own_files = {f.relative_to(ROOT).as_posix() for f in ROOT.rglob("*")}
    file_names = {f.name for d in (ROOT, pathlib.Path("scripts"), pathlib.Path("../docs"))
                  for f in d.rglob("*")} | {f.name for f in pathlib.Path(".").iterdir()}
    bad = 0
    files = ([pathlib.Path(a) for a in args]
             or sorted(ROOT.rglob("*.lean")) + [ROOT.with_suffix(".lean")])
    for f in files:
        found = [(line, s) for line, s in citations(f)
                 if s.lstrip(".").removeprefix("_root_.") not in known]
        found += [(line, s) for line, s in paths(f) if not path_exists(s, own_files, file_names)]
        for line, s in sorted(found):
            print(f"{f}:{line}: {s}")
            bad += 1
    print(f"citations: {bad} not found", file=sys.stderr)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
