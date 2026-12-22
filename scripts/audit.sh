#!/usr/bin/env bash
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Audit the Lean sources of the library (Lantana) and its tests (LantanaTest): no sorry, admit,
# axiom or native_decide, and no `set_option` but those of the list below, each with its reason
# (a mention in a comment, a docstring or a string is not a use). So no heartbeats, recursion
# depth or size of instance search raised, no kernel check disabled, and no check of instance
# declarations off beyond one declaration. The package NoStepIndex has its own check of the
# axioms (no-step-index/scripts/check-all.sh, step 6).
# Usage: scripts/audit.sh [dir]   (default: the repository root)
set -euo pipefail
root=${1:-$(dirname "$0")/..}
# The tactic `admit`, not the English word in a comment: at the start of a line or after `by`,
# `;`, `(`, `·` or `<;>`.
admit='(^|\bby|[;(·>])\s*admit\b'
pat='\bsorry\b|'"$admit"'|^\s*axiom\b|\bnative_decide\b'
hits=$(grep -rnE --include='*.lean' --exclude-dir=.lake "$pat" "$root/Lantana" \
  "$root/Lantana.lean" "$root/LantanaTest" "$root/LantanaTest.lean" || true)
if [ -n "$hits" ]; then
  echo "$hits"
  echo "audit: forbidden construct found (see above)"
  exit 1
fi
python3 - "$root" <<'EOF'
import pathlib, re, sys

# The options a source may set: (option, value or None for any, whether `in` is required), each
# with its reason.
ALLOWED = [
    # Iris-Lean's convention for a proof-mode instance whose hypothesis is an input that the
    # check of instance declarations takes for an output: the check is off for that one
    # instance, never for a section.
    (r"synthInstance\.checkSynthOrder", "false", True),
    # Options that only change what is printed or traced (tests of the printers and messages).
    (r"pp\..+", None, False),
    (r"trace\..+", None, False),
    # A notation whose expansion is the `add` in scope at its use, a variable of the section
    # (`+ₒ` of Lantana/Algebra/OCM.lean): hygiene is off for that one notation command.
    (r"hygiene", "false", True),
]
# The commands that `hygiene false in` may precede: notations and macros.
NOTATION = re.compile(r"\s*((scoped|local)\s+)?(notation|infixl?|infixr|prefix|postfix|macro"
                      r"|macro_rules|syntax)\b")
USE = re.compile(r"\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?")


def blank(s):
    return re.sub(r"[^\n]", " ", s)


def code(text):
    """The text with its comments, docstrings and strings blanked, lines kept."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append(blank(text[i]))
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.append(blank(text[i:j]))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(blank(text[i:j + 1]))
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


root = pathlib.Path(sys.argv[1])
files = [root / "Lantana.lean", root / "LantanaTest.lean"]
for lib in ("Lantana", "LantanaTest"):
    files += sorted((root / lib).rglob("*.lean"))
bad, uses = [], {}
for path in files:
    text = code(path.read_text(encoding="utf-8"))
    for m in USE.finditer(text):
        opt, val, scoped = m.group(1), m.group(2), bool(m.group(3))
        use = f"set_option {opt} {val}" + (" in" if scoped else "")
        ok = any(re.fullmatch(o, opt) and (v is None or v == val) and (scoped or not r)
                 for o, v, r in ALLOWED)
        if ok and opt == "hygiene" and not NOTATION.match(text, m.end()):
            ok = False
        if ok:
            key = re.sub(r"(pp|trace)\..*", r"\1.*", use)
            uses[key] = uses.get(key, 0) + 1
        else:
            line = text.count("\n", 0, m.start()) + 1
            bad.append(f"{path.relative_to(root)}:{line}: {use}")
for b in bad:
    print(b)
if bad:
    print("audit: an option outside the list of scripts/audit.sh (see above)")
    sys.exit(1)
print("audit: ok (options: " + ", ".join(f"{n} × {u}" for u, n in sorted(uses.items())) + ")")
EOF
