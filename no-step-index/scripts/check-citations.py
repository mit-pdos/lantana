#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Check the citations of declarations in the comments of the package NoStepIndex.
#
# Every backquoted span of a comment (docstring, module docstring, block or line comment) of a
# file under NoStepIndex/ that is one identifier containing `_` or `.` is looked up among
#   * the constants of `import NoStepIndex` (the package and the imported modules of its
#     dependencies), from `lake env lean --run scripts/AllNames.lean`;
#   * the declarations found in the sources of ../.lake/packages (dependencies' modules that the
#     package does not import), with the Rocq names that Iris-Lean records (`@[rocq_alias n]`);
#   * the syntax keywords of those sources and of the toolchain (tactics such as `hl_norm`).
# A citation matches a declaration when its components are the last components of the
# declaration's name (so `Fits.mono` matches `NoStepIndex.Fits.mono`), or of a namespace (spans
# that are no citation, such as file names and `x.1`, are skipped: NOT_CITATION). A citation that matches
# nothing is printed, as `file:line: name`, and marked `[Lantana]` when it names a declaration of
# the enclosing repository's Lantana sources (../Lantana, ../LantanaTest), which comparison tables
# cite on purpose. The exit status is 1 when anything is printed.
#
# Usage, from the package directory, on a built tree:
#   python3 scripts/check-citations.py [--names FILE] [PATH ...]
# where FILE is a saved output of scripts/AllNames.lean (otherwise it is run), and the PATHs, if
# given, are the files to check instead of NoStepIndex/ (a Markdown file is checked whole).
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path("NoStepIndex")
PACKAGES = pathlib.Path("../.lake/packages")
LANTANA = [pathlib.Path("../Lantana"), pathlib.Path("../LantanaTest")]

IDENT = re.compile(r"\.?[^\W\d][\w'!?]*(?:\.(?:[^\W\d][\w'!?]*|\d+))*")
# Spans that are no citation: a file name; a subscripted letter of mathematics (`C_R`, `e_n`); a
# projection of a local variable (`x.1`, `C.iface`, `C'.spec`); a fragment of names (`_sub`).
NOT_CITATION = re.compile(r"\.(?:lean|v|md|py|sh|toml|json|olean|ilean)$|^[^\W\d_]'?_[^\W_]{1,2}$"
                          r"|^[^\W\d_][\d']*\.|^_")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped)"
    r"\s+)*(?:def|theorem|lemma|abbrev|instance|class(?:\s+inductive)?|structure|inductive|opaque"
    r"|axiom|alias)\s+([^\s:({\[⦃]+)")
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:noncomputable\s+)?section\b")
END = re.compile(r"^\s*end\b(?:\s+(\S+))?")
CTOR = re.compile(r"^\s*\|\s*([^\W\d][\w'!?]*)")
FIELD = re.compile(r"^\s+([^\W\d][\w'!?]*)\s*(?:\{[^}]*\}\s*|\([^)]*\)\s*|\[[^\]]*\]\s*)*:")
ALIAS = re.compile(r"rocq_alias\s+([^\s\],]+)")  # Iris-Lean's record of a Rocq name
KEYWORD = re.compile(r"\"([^\W\d][\w'!?]*)\"")
SYNTAX_LINE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:scoped\s+|local\s+)?"
                         r"(?:syntax|macro|elab|notation|infix[lr]?|prefix|postfix|declare_syntax_cat"
                         r"|register_option|register_simp_attr|register_builtin_option)\b")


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


def citations(path):
    """The backquoted identifiers with `_` or `.` in the comments of a Lean file, or in the whole
    of a Markdown file."""
    text = path.read_text(encoding="utf-8")
    for start, body in [(1, text)] if path.suffix == ".md" else comments(text):
        for m in re.finditer(r"`([^`]+)`", body):
            s = m.group(1)
            if IDENT.fullmatch(s) and ("_" in s or "." in s) and not NOT_CITATION.search(s):
                yield start + body.count("\n", 0, m.start()), s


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
                for a in ALIAS.findall(ln):
                    names.add("Rocq." + a)
                if SYNTAX_LINE.match(ln):
                    keywords.update(KEYWORD.findall(ln))
    return names, keywords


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
    lantana, _ = source_decls(LANTANA)
    own, own_kw = source_decls([ROOT])
    known = segments(env | pkg | own) | pkg_kw | core_kw | own_kw
    known_lantana = segments(lantana)
    bad = 0
    files = [pathlib.Path(a) for a in args] or sorted(ROOT.rglob("*.lean"))
    for f in files:
        for line, s in citations(f):
            name = s.lstrip(".").removeprefix("_root_.")
            if name in known:
                continue
            tag = " [Lantana]" if name in known_lantana else ""
            print(f"{f}:{line}: {s}{tag}")
            bad += 1
    print(f"citations: {bad} not found", file=sys.stderr)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
