#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""List the cited paths of documents that do not exist.

A cited path is a backquoted span that ends in .lean, .md, .py or .sh and contains a '/'.  It
may name several files, with braces (`Trace/Adequacy/{Step,Alloc}.lean`) or a glob
(`Ghost/Lib/*.lean`).  A path exists if it resolves from the repository root, from
no-step-index/ or from no-step-index/NoStepIndex/; for a glob, if it matches a file there.  A
path in the tree of a commit, `REV:path` (`7ac9ebc^:no-step-index/NoStepIndex/Pilot/Until.lean`),
exists if git finds it there, from the repository root.

Usage: scripts/check-doc-paths.py DOC.md [DOC.md ...]
Prints `doc:line: path` for every cited path that does not exist, and exits with 1 if any.
"""

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BASES = (ROOT, ROOT / "no-step-index", ROOT / "no-step-index" / "NoStepIndex")
SPAN = re.compile(r"`([^`\n]+)`")
AT_REV = re.compile(r"^([0-9a-f]{7,40}[\^~0-9]*):(.+)$")
EXTENSIONS = (".lean", ".md", ".py", ".sh")


def expand(path):
    """Expand the first brace group of `path`, recursively."""
    m = re.search(r"\{([^{}]*)\}", path)
    if not m:
        return [path]
    out = []
    for alt in m.group(1).split(","):
        out.extend(expand(path[:m.start()] + alt.strip() + path[m.end():]))
    return out


def exists(path):
    m = AT_REV.match(path)
    if m:
        rev, rel = m.groups()
        return subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", f"{rev}:{rel}"],
                              capture_output=True).returncode == 0
    path = path.removeprefix("./")
    for base in BASES:
        if any(c in path for c in "*?["):
            if any(base.glob(path)):
                return True
        elif (base / path).exists():
            return True
    return False


def cited(text):
    """The cited paths of a document, with their line numbers."""
    for lineno, line in enumerate(text.splitlines(), 1):
        for m in SPAN.finditer(line):
            span = m.group(1).strip()
            # A span may be a path followed by a declaration or a comment: keep the path.
            span = span.split()[0] if span.split() else span
            if "/" not in span or not span.endswith(EXTENSIONS):
                continue
            if "://" in span:
                continue
            yield lineno, span


def main(argv):
    if not argv:
        print(__doc__.strip().splitlines()[-2], file=sys.stderr)
        return 2
    missing = 0
    for doc in argv:
        text = pathlib.Path(doc).read_text(encoding="utf-8")
        for lineno, span in cited(text):
            bad = [p for p in expand(span) if not exists(p)]
            for p in bad:
                print(f"{doc}:{lineno}: {p}" if p == span else f"{doc}:{lineno}: {p} (in {span})")
                missing += 1
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
