#!/usr/bin/env python3
# Copyright (c) The Lantana-Lean Contributors
# Released under Apache 2.0 license as described in the file LICENSE.
"""The naming lint of `docs/naming.md`, over a declaration dump of `scripts/naming/Dump.lean`.

    python3 scripts/naming/lint.py [--tree] DUMP.tsv [DUMP.tsv ...]

Checks the Lantana and LantanaTest declarations of the dumps (Iris-Lean's are skipped) and
prints one line per violation; exit code 1 if there is any.  The accepted exceptions are in
ALLOW, EXCEPTIONS and SAME_OK below, each with its reason.

With `--tree` the dumps are those of the tree the lint is run from: `scripts/naming/lint.sh`
makes them and runs it so, from the root.  Then the sources tell a field of a structure from a
theorem (`is_projection`), which the rule for a theorem named in lowerCamelCase needs, and the
entries of EXCEPTIONS, which are findings of that tree, are applied; one that matches no
finding is a violation too.  Without `--tree` that rule is off and no entry of EXCEPTIONS is
applied or asked to match: the package's check (`no-step-index/scripts/naming-lint.sh`) runs
the lint so on the package's dump and compares the findings with its own list.
"""
import fnmatch, re, sys

ALLOW = {
    # Iris-Lean's functor and functor-bundle names are UpperCamelCase (`AuthURF`, `GFunctor`).
    'functor': re.compile(r'(F|RF|URF|GF|OF)$'),
    # An order relation implementing `LE` or `LT` is `le` or `lt`, as the class's field
    # (`Model.Obligations.le`, `Measure.lt`; docs/naming.md, §2).
    'order': {'le', 'lt'},
}
# The findings that stay, as `name: message` with `*` for any text, each group with its reason
# (docs/naming.md, §3).
EXCEPTIONS = [
    # The declarations of `Lantana/HeapLang/` that restate one of Iris-Lean's HeapLang
    # (`Iris/HeapLang/Syntax.lean`, `Iris/HeapLang/Notation.lean`) keep its name.
    'Lantana.HeapLang.Exp.binop: `binop` is written `binOp` elsewhere',
    'Lantana.HeapLang.Exp.unop: `unop` is written `unOp` elsewhere',
    'Lantana.HeapLang.unexpBinop: `Binop` is written `BinOp` elsewhere',
    'Lantana.HeapLang.unexpUnop: `Unop` is written `UnOp` elsewhere',
    'Lantana.HeapLang.loc_add_*: beside the family `Loc.add…` (write `Loc.add_*`)',
    # The package's names, which their twins in Lantana keep: Iris's name for the propositions of
    # its program logic (`iProp Σ`), and the word of a signature for its propositions, `S.iProp`.
    'Lantana.iProp: Type-valued definition in lowerCamelCase (write it in UpperCamelCase)',
    'Lantana.HeapLang.Sig.iProp: Type-valued definition in lowerCamelCase (write it in '
    'UpperCamelCase)',
    'Lantana.ToyMach.Sig.iProp: Type-valued definition in lowerCamelCase (write it in '
    'UpperCamelCase)',
    # A theorem named after the declaration that its conclusion states, outside Lantana, which
    # the dump does not list: Iris-Lean's class `FromAssumption`, Lean's `List.filterMap`.
    'Lantana.Budget.IsFund.fromAssumption: theorem named in lowerCamelCase (theorems are '
    'snake_case)',
    'List.Nodup.filterMap: theorem named in lowerCamelCase (theorems are snake_case)',
]
# Words that the convention replaces in the names of theorems and instances, and as the name
# of a definition (docs/naming.md, §1): word -> replacement.
VOCAB = {'ex': 'exists', 'exist': 'exists', 'all': 'forall', 'mon': 'mono', 'idemp': 'idem',
         'included': 'inc', 'impl': 'imp', 'l': 'left', 'r': 'right', 'upd': 'update',
         'subseteq': 'subset', 'mult': 'mul', 'expn': 'pow'}
# `all` meaning "for all the roots" (not ∀) in these lemma families.
VOCAB_OK = re.compile(r'_forest_all$')
# Abbreviations of a definition's name, which a name spells out (docs/naming.md, §1):
# word -> (replacement, module prefix where it is checked; None for everywhere).
ABBREV = {'sf': ('strongFair', None), 'ndf': ('noDischarge', None), 'nd': ('noDischarge', None),
          'lef': ('stayOrStep', None), 'ndLe': ('noDischargeLe', None),
          'obls': ('obligations', None), 'wits': ('witnesses', None),
          # elsewhere `wf` is "well-formed" (`Model.oforest_wf`)
          'wf': ('weakFair', 'Lantana.Temporal.Fairness')}
GREEK = set('αβγδεζηθικλμνξοπρστυφχψωΓΔΘΛΞΠΣΦΨΩℓ')
DEFS = ('def', 'abbrev', 'opaque')
TYPES = ('class', 'structure', 'inductive')


def up(c):
    return c.isupper() and c not in GREEK


def clean(n):
    return re.sub(r'^_private\.[^0]*\.0\.', '', n)


def noise(n, k):
    last = n.split('.')[-1]
    if re.search(r"[^\w'?!ℓ₀-₉]", last):
        return True  # notation, syntax and macro declarations
    if last.startswith(('term', 'hl_', 'command', 'tactic')):
        return True
    if last in ('noConfusionType', 'ctorElimType', 'mk') or re.match(r'(repr|decEq|default|match|proof)_\d', last):
        return True
    if re.search(r'\.(eq_\d+|eq_def|congr_eq_\d+|congr_simp)$', n):
        return True
    return False


TREE = '--tree' in sys.argv[1:]
rows = []
for path in (a for a in sys.argv[1:] if a != '--tree'):
    rows += [l.rstrip('\n').split('\t') for l in open(path, encoding='utf-8')]
decls = {}
for r in rows:
    n, k, m = clean(r[0]), r[1], r[2]
    if m.split('.')[0] in ('Lantana', 'LantanaTest') and not noise(n, k):
        decls[n] = dict(k=k, m=m, rs=r[5], ln=r[6], priv=r[3], h=r[7] if len(r) > 7 else '',
                        cn=n)
# The kinds of the declarations of each name.
KINDS = {}
for n, d in decls.items():
    KINDS.setdefault(d['cn'], set()).add(d['k'])
# The declarations of each lowerCamelCase spelling of a last component: a theorem may be named
# after another declaration.
SPELL = {}
for r in rows:
    n = clean(r[0])
    last = n.split('.')[-1]
    SPELL.setdefault(last[:1].lower() + last[1:], set()).add(n)
# The lines of the constructors of each structure and class.
CTOR_LINES = {}
for r in rows:
    if r[1] == 'ctor':
        CTOR_LINES.setdefault('.'.join(clean(r[0]).split('.')[:-1]), set()).add(r[6])
# The definitions `Foo.bar` of an assertion family of the library, by their flat spelling
# `fooBar`; the definitions of the tests name no family.
FLAT = {}
for d in decls.values():
    parts = d['cn'].split('.')
    if (d['k'] in DEFS and d['m'].startswith('Lantana.') and len(parts) >= 2 and up(parts[-2][0])
            and parts[-1][:1].islower()):
        flat = parts[-2][:1].lower() + parts[-2][1:] + parts[-1][:1].upper() + parts[-1][1:]
        FLAT.setdefault(flat, '.'.join(parts[-2:]))
# The last components of the definitions of the library: a theorem named after one of them is
# named after that definition, not after a flat spelling (`Sig.oblInv` beside `Obl.inv`).
DEF_LAST = {d['cn'].split('.')[-1] for d in decls.values()
            if d['k'] in DEFS and d['m'].startswith('Lantana.')}
DEF_NAMES = {d['cn'] for d in decls.values() if d['k'] in DEFS}
# The words of the library with their casing: its namespaces and types (`OWit`, `TrProp`).
WORDS = {}
for d in decls.values():
    if not d['m'].startswith('Lantana.'):
        continue
    parts = d['cn'].split('.')
    for c in parts[:-1] + (parts[-1:] if d['k'] in TYPES else []):
        if len(c) >= 4 and up(c[0]):
            WORDS.setdefault(c.lower(), set()).add(c)


def camel(c):
    """The camel-case words of a name component (`unexpBinOp` -> unexp, Bin, Op)."""
    return re.findall(r'[A-Z]+(?![a-z])|[A-Z]?[a-z0-9]+|[A-Z]', c)


# Two words that the namespaces, types and constructors write apart (`BinOp`, `PointsTo`).
APART = {}
for d in decls.values():
    parts = d['cn'].split('.')
    for c in parts[:-1] + (parts[-1:] if d['k'] in TYPES or d['k'] == 'ctor' else []):
        ws = camel(c)
        for a, b in zip(ws, ws[1:]):
            if len(a) >= 2 and len(b) >= 2 and a.isalpha() and b.isalpha():
                APART.setdefault((a + b).lower(), a + b)
# The first words of the members of each namespace (`Lantana.Obl`: discharge, fuel, ...).
FAMILY = {}
for d in decls.values():
    parts = d['cn'].split('.')
    FAMILY.setdefault('.'.join(parts[:-1]), set()).add(parts[-1].split('_')[0])

bad = []


def flag(n, d, msg):
    bad.append((f"{d['m'].replace('.', '/')}.lean:{d['ln']}: ", f"{n}: {msg}"))


def in_scope(parts, name):
    """Whether `name` is a definition in the namespace `parts` or one of its prefixes."""
    return any('.'.join(parts[:i] + [name]) in DEF_NAMES for i in range(len(parts), -1, -1))


def is_projection(d, parts):
    """Whether a theorem is a field of a structure or class, or a parent projection `toX` of one:
    the dump gives their Prop-valued projections as theorems.  A parent projection is at the line
    of the constructor, and the source of a field starts with its name at the line of the dump."""
    owner = '.'.join(parts[:-1])
    if not KINDS.get(owner, set()) & {'structure', 'class'}:
        return False
    if re.match(r'to[A-Z]', parts[-1]) and d['ln'] in CTOR_LINES.get(owner, ()):
        return True
    try:
        with open(d['m'].replace('.', '/') + '.lean', encoding='utf-8') as f:
            line = f.readlines()[int(d['ln']) - 1]
    except (OSError, ValueError, IndexError):
        return False
    return re.match(re.escape(parts[-1]) + r"(?![\w'])", line.strip()) is not None


def check_words(n, d, parts, last):
    """The checks on the words of the name of a theorem or of a named instance."""
    toks = [t for t in last.split('_') if t]
    if not VOCAB_OK.search(last):
        for t in toks:
            if t in VOCAB:
                flag(n, d, f'word `{t}` (write `{VOCAB[t]}`)')
    for t in toks:
        if t in ABBREV and (ABBREV[t][1] is None or d['m'].startswith(ABBREV[t][1])):
            flag(n, d, f'abbreviation `{t}` (write `{ABBREV[t][0]}`)')
    head = toks[0] if toks else ''
    if (head in FLAT and head != last and head not in DEF_LAST
            and not in_scope(parts[:-1], head)):
        flag(n, d, f'named after `{head}`, which is `{FLAT[head]}` (write `{FLAT[head]}_…`)')
    if len(toks) < 2 or not head[:1].islower() or in_scope(parts[:-1], head):
        return
    rest = last[len(head) + 1:]
    # `obl_discharge_leaf_roots` beside the family `Obl.discharge_*` of the same namespace
    fam = head[:1].upper() + head[1:]
    if toks[1] in FAMILY.get('.'.join(parts[:-1] + [fam]), ()):
        flag(n, d, f'beside the family `{fam}.{toks[1]}…` (write `{fam}.{rest}`)')
    # `Crash.crash_adequacy`: the namespace repeated, unless it is a class (a field named after it)
    owner = parts[-2] if len(parts) > 1 else ''
    if (d['k'] == 'theorem' and head == owner[:1].lower() + owner[1:]
            and not KINDS.get('.'.join(parts[:-1]), set()) & set(TYPES)):
        flag(n, d, f'repeats its namespace `{owner}` (write `{rest}`)')


for n, d in sorted(decls.items()):
    k, rs = d['k'], d['rs']
    parts = d['cn'].split('.')
    last = parts[-1].rstrip("'")
    if '__' in last:
        flag(n, d, 'double underscore')
    if k in DEFS or k in TYPES or k in ('theorem', 'instance', 'ctor'):
        for w in camel(last):
            # two words written as one (`unexpBinop`, of `BinOp`)
            if len(w) >= 4 and w.lower() in APART and not last.startswith('inst'):
                sp = APART[w.lower()]
                sp = (sp[:1].upper() if up(w[0]) else sp[:1].lower()) + sp[1:]
                flag(n, d, f'`{w}` is written `{sp}` elsewhere')
            # an abbreviation inside a camel-case name (`workerObls`)
            if (k in DEFS or k in TYPES) and w.lower() in ABBREV and ABBREV[w.lower()][1] is None:
                flag(n, d, f'abbreviation `{w}` (write `{ABBREV[w.lower()][0]}`)')
    # a word cased differently from the namespace or type it comes from (`OwitRel`, of `OWit`)
    if up(last[0]) and (k in DEFS or k in TYPES):
        for w, cased in WORDS.items():
            if last.lower().startswith(w) and not any(last.startswith(c) for c in cased):
                flag(n, d, f'`{last[:len(w)]}` is cased `{sorted(cased)[0]}` elsewhere')
    if k == 'theorem':
        toks = [t for t in last.split('_') if t]
        if any(up(t[0]) and t not in ('True', 'False') for t in toks):
            flag(n, d, 'theorem name with an UpperCamelCase word (write it in lowerCamelCase)')
        if TREE and '_' not in last and re.search(r'[a-z0-9][A-Z]', last):
            # a lowerCamelCase theorem name must be the name of another declaration (the
            # definition its conclusion states) or a projection of a structure or class
            if not SPELL.get(last, set()) - {d['cn']} and not is_projection(d, parts):
                flag(n, d, 'theorem named in lowerCamelCase (theorems are snake_case)')
        check_words(n, d, parts, last)
        if re.fullmatch(r'N[a-z0-9]*_.*', last):
            flag(n, d, 'namespace constant `N…` (write `fooN`)')
    elif k in DEFS:
        if last.startswith('inst'):
            continue
        if '_' in last.strip('_'):
            flag(n, d, 'definition with an underscore (definitions are lowerCamelCase)')
        if rs in ('Prop', 'Type') and not up(last[0]) and last not in ALLOW['order']:
            flag(n, d, f'{rs}-valued definition in lowerCamelCase (write it in UpperCamelCase)')
        if rs == '-' and up(last[0]) and not ALLOW['functor'].search(last):
            flag(n, d, 'term-valued definition in UpperCamelCase (write it in lowerCamelCase)')
        if re.fullmatch(r'N[a-z0-9]*', last):
            flag(n, d, 'namespace constant `N…` (write `fooN`)')
        if len(last) > 1 and last in VOCAB:
            flag(n, d, f'definition named `{last}` (write `{VOCAB[last]}`)')
    elif k in TYPES:
        if not up(last[0]) or '_' in last:
            flag(n, d, 'type not in UpperCamelCase')
    elif k == 'ctor':
        if up(last[0]) or '_' in last.rstrip('_'):
            flag(n, d, 'constructor not in lowerCamelCase')
    elif k == 'instance':
        if up(last[0]):
            flag(n, d, 'instance name starting with an upper-case letter')
        if not last.startswith('inst'):
            check_words(n, d, parts, last)

# A namespace that mirrors one of an enclosing namespace (`HeapLang.Obl` beside `Obl`): inside
# the enclosing namespace, the copy shadows the original (docs/naming.md, §1). A test declares in
# the namespace of its path (docs/naming.md, §2), which may mirror another test's.
NSPACES = {'.'.join(d['cn'].split('.')[:i]) for d in decls.values()
           for i in range(1, len(d['cn'].split('.')))}
for n, d in sorted(decls.items()):
    p = d['cn'].split('.')[:-1]
    if d['m'].startswith('LantanaTest.') and '.'.join(p) == d['m']:
        continue
    for j in range(1, len(p) - 1):
        orig = '.'.join(p[:j] + [p[-1]])
        if orig in NSPACES:
            flag(n, d, f'in `{".".join(p)}`, which mirrors `{orig}` (put it in `{orig}`)')
            break

# Two theorems of the library with the same statement: one fact under two names.  The
# restatements kept on purpose, with their reasons:
SAME_OK = [
    # a client over the stable flag states the safety of the same program as its base client
    {'HeapLang.Examples.FlagClient.safety_of',
     'HeapLang.Examples.FlagStableClient.flagClient_safety_of'},
    {'HeapLang.Examples.FlagClient.safety_adequacy',
     'HeapLang.Examples.FlagStableClient.flagClient_safety_adequacy'},
    {'HeapLang.Examples.HandoffClient.safety_adequacy',
     'HeapLang.Examples.HandoffFlagStableClient.handoffClient_safety_adequacy'},
    {'HeapLang.Examples.TaskQueueClient.safety_adequacy',
     'HeapLang.Examples.TaskQueueFlagStableClient.taskQueueClient_safety_adequacy'},
]
# An example under the budget framework (docs/budget.md, §8) is in the namespace `Budgeted` of the
# original and keeps its names: an end-to-end theorem there restates the original's.
def unbudgeted(name):
    return '.'.join(c for c in name.removeprefix('Lantana.').split('.') if c != 'Budgeted')

same = {}
for n, d in decls.items():
    if d['k'] == 'theorem' and d['h'] and not d['priv'] and d['m'].startswith('Lantana.'):
        same.setdefault(d['h'], []).append(n)
for ns in same.values():
    short = {unbudgeted(x) for x in ns}
    if len(short) > 1 and not any(short <= ok for ok in SAME_OK):
        for n in sorted(ns):
            others = ', '.join(sorted(x for x in short if x != unbudgeted(n)))
            flag(n, decls[n], f'same statement as {others} (keep one name)')

used = set()
out = []
for where, finding in bad:
    hit = [e for e in EXCEPTIONS if fnmatch.fnmatchcase(finding, e)] if TREE else []
    used.update(hit)
    if not hit:
        out.append(where + finding)
accepted = len(bad) - len(out)
out += [f'scripts/naming/lint.py: an exception that matches no finding: {e}'
        for e in EXCEPTIONS if TREE and e not in used]
for o in out:
    print(o)
print(f'{len(out)} naming violation(s) in {len(decls)} declarations, {accepted} findings of '
      f'the exceptions', file=sys.stderr)
sys.exit(1 if out else 0)
