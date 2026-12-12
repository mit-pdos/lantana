#!/usr/bin/env python3
"""The mechanical port of files of NoStepIndex to the general world.

Usage: port.py <package> <out> [--examples] [--libraries] [module path ...]

<package> is a copy of `no-step-index/` (it contains `NoStepIndex/`). The ported files are
written under <out>/NoStepIndex/. `--libraries` ports the library files of the list LIBRARIES
below; `--examples` ports every file of `Examples/` that the rules change; a module path
(relative to NoStepIndex, without `.lean`) ports that file with the rules of the examples.

The rules are in `docs/ghost-state-redesign-plan.md`, §5.1. A file is as general as it was:
where it had a variable signature `U` it has a variable `GF` (with `[InvIn GF U]` when the file
uses invariants); where it had a concrete signature `X` it has the world of invariants over `X`,
`Over X RegF`. The result is a starting point: the plan, §5.2, lists what is left to do by hand.
"""
import os
import re
import sys


def _inner(depth):
    return r'[^()]' if depth == 0 else r'(?:[^()]|\(%s*\))' % _inner(depth - 1)


ATOM = r'(?:[A-Za-z_][\w.]*(?:\.\{[^}]*\})?|\(%s*\))' % _inner(5)
TY = r'Type(?: \(max u v\)| \(max 1 v\)| u| 1)? → Type(?: \(max u v\)| \(max 1 v\)| u| 1)?'
IMPORTS = [(a + x, b + x) for x in ('Invariants', 'Registry', 'WorldOrder', 'Cut')
           for a, b in (('NoStepIndex.Model.Tower.', 'NoStepIndex.Model.InvTower.'),)]
IMPORTS += [('NoStepIndex/Model/Tower/%s.lean' % x, 'NoStepIndex/Model/InvTower/%s.lean' % x)
            for x in ('Invariants', 'Registry', 'WorldOrder', 'Cut')]
IMPORTS += [('NoStepIndex.Model.Tower.Decoder', 'NoStepIndex.Model.Ghost.Labels'),
            ('NoStepIndex/Model/Tower/Decoder.lean', 'NoStepIndex/Model/Ghost/Labels.lean'),
            ('NoStepIndex.Model.Labels.Saved', 'NoStepIndex.Model.Saved.Saved')]
# The library files that the rules port, and what each uses. (The two adequacy files of
# HeapLang need edits by hand after the rules; their text is in the check.)
LIBRARIES = {
    'Model/Contracts/DescentTower': 'tower',
    'Model/Regimes/BIMeasure': 'tower',
    'Model/Tokens/InvFam': 'inv',
    'ProgramLogic/Level/WeakestPre': 'inv',
    'ProgramLogic/Level/Compose': 'inv',
    'ProgramLogic/Level/Adequacy': 'inv',
    'ProgramLogic/Level/Level': 'inv',
    'ProgramLogic/Knowledge/ClaimsTower': 'inv',
    'ProgramLogic/Knowledge/LicenceTower': 'inv',
    'ProgramLogic/Stored/Judgment': 'inv',
    'ProgramLogic/Tokens/Table': 'inv',
}
# The abbreviations of the examples that take the signature as an argument.
ABBREVS = ('QProp|Cfg|QIface|FProp|FIface|HProp|OProp|KProp|KCfg|SProp|Scope|scopeLE|scopeIndex|'
           'SCfg|SIface')
INV = re.compile(r'\b(invP|invU|inv |fupd|wsat|pwp|twp|pwpAt|InvGS|Registry|tagAt|IName|nspace|'
                 r'ownE|ownD|Iface|CallSpec)\b')
LAB = re.compile(r'\b(dec|Label|LabelAt|SubBlock|Block|Stratified|Solves|blockAt|LabelIn)\b')
NL = '(GF := Over NoLabels RegF)'


def mode_of(s):
    """What a file uses: invariants, labels only, or the tower only."""
    if INV.search(s):
        return 'inv'
    return 'labels' if LAB.search(s) else 'tower'


def gf_of(u):
    """The ghost state that stands where the signature `u` stood."""
    return 'GF' if u == 'U' else '(Over %s RegF)' % u


def port(s, mode=None, example=True):
    mode = mode or mode_of(s)
    for a, b in IMPORTS:
        s = s.replace(a, b)
    # the one structure of the examples that binds the signature and uses it
    s = s.replace('(U : Type → Type) [InvGS I QBase U]',
                  '(GF : Type → Type) [∀ X, UCMRA (GF X)]\n    (U : Type → Type) [InvIn GF U] '
                  '[InvGS I QBase U]')
    s = re.sub(r'\bQueueKit I U\b', 'QueueKit I GF U', s)
    # binders
    tail = {'inv': ' {U : %s} [InvIn GF U]', 'labels': ' {U : %s}', 'tower': '%.0s'}[mode]
    s = re.sub(r'\{U : (%s)\}' % TY,
               lambda m: ('{GF : %s}\n  [∀ X, UCMRA (GF X)]' + tail) % (m.group(1), m.group(1)), s)
    s = re.sub(r'\(U : (%s)\)(?! \[InvIn)' % TY,
               lambda m: '(GF : %s)\n    [∀ X, UCMRA (GF X)]' % m.group(1), s)
    if example:
        s = re.sub(r'\b(%s)((?: %s)*?) U\b' % (ABBREVS, ATOM),
                   lambda m: '%s%s GF' % (m.group(1), m.group(2)), s)
    # types
    s = re.sub(r'\b(IProp|World|ProgramRank) (?=[A-Z(])(%s) (%s) (%s)' % (ATOM, ATOM, ATOM),
               lambda m: '%s %s %s %s' % (m.group(1), m.group(2), m.group(3), gf_of(m.group(4))), s)
    s = re.sub(r'\b(Carrier|Hlt) (?=[A-Z(])(%s) (%s)' % (ATOM, ATOM),
               lambda m: '%s %s %s' % (m.group(1), m.group(2), gf_of(m.group(3))), s)
    s = re.sub(r'\bLabelAt (?=[A-Z(])(%s) (%s)' % (ATOM, ATOM),
               lambda m: 'LabelAt %s %s %s' % (m.group(1), gf_of(m.group(2)), m.group(2)), s)
    s = re.sub(r'\b(Label|SubBlock|Block) (?=[A-Z(])(%s) (%s) (%s)' % (ATOM, ATOM, ATOM),
               lambda m: '%s %s %s %s %s' % (m.group(1), m.group(2), m.group(3),
                                             gf_of(m.group(4)), m.group(4)), s)
    s = re.sub(r'\bInvGS (?=[A-Z(])(%s) (%s) (%s)' % (ATOM, ATOM, ATOM),
               lambda m: 'LabelGS %s %s %s %s' % (m.group(1), m.group(2), gf_of(m.group(3)),
                                                  m.group(3)), s)
    s = s.replace('InvGS.interp', 'LabelGS.interp').replace('`InvGS`', '`LabelGS`')
    # named arguments
    s = re.sub(r'\(U := (%s)\)' % ATOM, lambda m: '(GF := GF)' if m.group(1) == 'U'
               else '(GF := %s) (U := %s)' % (gf_of(m.group(1))[1:-1], m.group(1)), s)
    s = re.sub(r'(exists_heap_init\w*(?: \(\w+ := [^()]*\))*?) \(U := [^()]*\)', r'\1', s)
    # first-order ghost state
    s = re.sub(r'\b(?:Pred\.)?ownM \(World\.base (%s) : World (%s) (%s) (%s)\)'
               % (ATOM, ATOM, ATOM, ATOM),
               lambda m: '(ownBase %s : IProp %s %s %s)' % m.groups(), s)
    s = re.sub(r'\b(?:Pred\.)?ownM \(World\.base (%s)\)' % ATOM,
               lambda m: 'ownBase %s' % m.group(1), s)
    if example:
        # closed developments choose their world at adequacy
        s = re.sub(r'\bnoLabelDec((?: \(\w+ := [^()]*\))+)',
                   lambda m: 'noLabelDec%s %s' % (m.group(1), NL), s)
        s = re.sub(r'(?<![`(])\bnoLabelDec\b(?! \(|`|\))', '(noLabelDec %s)' % NL, s)
        s = s.replace(':= noLabelDec)', ':= noLabelDec %s)' % NL)
        s = re.sub(r'\b(pwpAt_adequacy_\w*noLabels)((?: \(\w+ := [^()]*\))*)',
                   lambda m: '%s%s %s' % (m.group(1), m.group(2), NL), s)
        s = re.sub(r'\bownG\b', 'ownBaseIn', s)
        s = s.replace('RegCamIn.inj', 'BaseIn.inj').replace('RegCamIn', 'TokenIn')
        s = s.replace('ownM_heapInit_tokFree', 'ownBase_heapInit_tokFree')
        s = s.replace('ownM_heapInit', 'ownBase_heapInit')
        s = s.replace('tagAt_holds_cell', 'tagAt_holds_point')
        s = re.sub(r'\bWorld\.cell (%s) (%s) \(Cell\.tag (%s)\)' % (ATOM, ATOM, ATOM),
                   lambda m: 'World.tagPoint %s %s %s' % m.groups(), s)
    return s


def main():
    args = sys.argv[1:]
    package, out = args[0], args[1]
    src = os.path.join(package, 'NoStepIndex')
    jobs = []
    for a in args[2:]:
        if a == '--libraries':
            jobs += [(m, mode, False) for m, mode in LIBRARIES.items()]
        elif a == '--examples':
            for d, _, fs in os.walk(os.path.join(src, 'Examples')):
                for f in sorted(fs):
                    if f.endswith('.lean'):
                        jobs.append((os.path.relpath(os.path.join(d, f), src)[:-5], None, True))
        else:
            jobs.append((a, None, True))
    n = 0
    for m, mode, example in sorted(jobs):
        text = open(os.path.join(src, m + '.lean'), encoding='utf-8').read()
        new = port(text, mode, example)
        if new != text:
            p = os.path.join(out, 'NoStepIndex', m + '.lean')
            os.makedirs(os.path.dirname(p), exist_ok=True)
            if not os.path.exists(p) or open(p, encoding='utf-8').read() != new:
                open(p, 'w', encoding='utf-8').write(new)
            n += 1
    print('files ported:', n)


if __name__ == '__main__':
    main()
