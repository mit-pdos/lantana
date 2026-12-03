#!/usr/bin/env python3
"""gen_client.py K MODE -- write build/client_MODE_K.lean: `HandoffClient.main_spec` with K more
callee specs in its context, which the proof never uses.  Run from the repository root.

MODE says where the K specs sit and in what form:
  unfolded   Lean hypotheses whose type is the spec's statement (`obtain ⟨μ, h⟩ := f_spec`)
  sealed     Lean hypotheses `Sealed (statement)`: a wrapper around the same statement
  named      Lean hypotheses `F_SPEC μ`, with `F_SPEC` an irreducible constant
  namedall   as `named`, and the proof's own five specs in that form too
  const      no hypothesis: the proof's own five specs are global constants (K is ignored)
  opaque     Lean hypotheses of type `True`
  iris       persistent hypotheses of the Iris context holding the statement of `Flag.set`
  irisnamed  the same behind a named, irreducible Iris proposition
"""
import os, re, sys
out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'build')
src = open('Lantana/HeapLang/Examples/HandoffClient.lean').read().split('\n')
start = next(j for j, l in enumerate(src) if l.startswith('theorem main_spec'))
stop = next(j for j in range(start + 1, len(src))
            if re.match(r'(/--|/-!|theorem |def |end |section |namespace )', src[j]))
body = src[start:stop]
while body and not body[-1].strip():
    body.pop()

header = '''import Sealed

noncomputable section
namespace Lantana.HeapLang.Examples.HandoffClient

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag isFlagTr flagTrSpec v1)
open Lantana.HeapLang.Examples.Handoff (HandoffG HandoffName isHandoff isTask taskAt
  handoffInvTrSpec handoffTr vNone)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [FairChoices Idx]
set_option linter.unusedSectionVars false

structure Sealed (P : Prop) : Prop where
  out : P

def SetSpecI (μ : Measure) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) : IProp GF :=
  iprop(□ ∀ Φ, (threadExpr i C hl(v(&Flag.set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ) -∗
      ((threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k) -∗ Φ hl_val(#())) -∗
      lWP hl(v(&Flag.set) #l) @ i {{ Φ }})

instance (μ : Measure) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    Persistent (SetSpecI (GF := GF) (Idx := Idx) μ lc i l G p K k ℓ C) := by
  unfold SetSpecI; infer_instance

theorem setSpecI_intro {μ : Measure} (h : ∀ (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&Flag.set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}}) (lc : Fuel) (i : ThreadId) (l : Loc)
    (G : OblIds) (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} SetSpecI (Idx := Idx) μ lc i l G p K k ℓ C := h lc i l G p K k ℓ C

attribute [irreducible] SetSpecI

'''
pool = [('Flag.init_spec', 'FLAG_INIT'), ('Flag.set_spec', 'FLAG_SET'),
        ('Flag.wait_spec', 'FLAG_WAIT'), ('Flag.init_thread_spec', 'FLAG_INIT_THREAD'),
        ('Flag.set_thread_spec', 'FLAG_SET_THREAD'), ('Handoff.send_spec', 'HANDOFF_SEND'),
        ('Handoff.receive_spec', 'HANDOFF_RECEIVE'), ('FlagStable.init_spec', 'FLAGST_INIT'),
        ('FlagStable.set_spec', 'FLAGST_SET'), ('FlagStable.wait_spec', 'FLAGST_WAIT'),
        ('FlagStable.init_thread_spec', 'FLAGST_INIT_THREAD'),
        ('FlagStable.set_thread_spec', 'FLAGST_SET_THREAD'), ('Nondet.nest_spec', 'NONDET_NEST'),
        ('Nondet.nondet_spec', 'NONDET_NONDET'), ('ExtendedInt.lwp_lt', 'EXTINT_LT')]
own = [('fi', 'Flag.init_spec', 'FLAG_INIT', 'FlagInit'),
       ('fs', 'Flag.set_spec', 'FLAG_SET', 'FlagSet'),
       ('fw', 'Flag.wait_spec', 'FLAG_WAIT', 'FlagWait'),
       ('hs', 'Handoff.send_spec', 'HANDOFF_SEND', 'HandoffSend'),
       ('hr', 'Handoff.receive_spec', 'HANDOFF_RECEIVE', 'HandoffReceive')]


def gen(K, mode):
    out = list(body)
    out[0] = out[0].replace('main_spec', 'main_spec_x')
    lean_at = next(j for j, l in enumerate(out) if 'Handoff.receive_spec (GF := GF)' in l) + 1
    iris_at = next(j for j, l in enumerate(out) if l.strip().startswith('iintro %Φ !>')) + 1
    lean_extra, iris_extra = [], []
    for n in range(K):
        s, nm = pool[n % len(pool)]
        args = (f'0 i (Loc.mk {n}) ({{kl, kc}} : OblIds) (.thread i) '
                f'({{kl, kc}} : OblIds) kl 0 []')
        if mode == 'unfolded':
            lean_extra.append(f'  obtain ⟨μX{n}, hX{n}⟩ := {s} (GF := GF) (Idx := Idx)')
        elif mode == 'sealed':
            lean_extra.append(f'  obtain ⟨μX{n}, hX{n}⟩ : ∃ μ, Sealed _ := '
                              f'(let ⟨μ, h⟩ := {s} (GF := GF) (Idx := Idx); ⟨μ, ⟨h⟩⟩)')
        elif mode in ('named', 'namedall'):
            lean_extra.append(f'  obtain ⟨μX{n}, hX{n}⟩ := {nm}.ex (GF := GF) (Idx := Idx)')
        elif mode == 'opaque':
            lean_extra.append(f'  have hX{n} : True := trivial')
        elif mode == 'iris':
            iris_extra.append(f'  ihave #SX{n} := hfs {args}')
        elif mode == 'irisnamed':
            iris_extra.append(f'  ihave #SX{n} := setSpecI_intro (Idx := Idx) hfs {args}')
    out[iris_at:iris_at] = iris_extra
    out[lean_at:lean_at] = lean_extra
    text = '\n'.join(out)
    if mode == 'namedall':
        for t, s, nm, sk in own:
            text = text.replace(f'obtain ⟨μ{t}, h{t}⟩ := {s} (GF := GF)',
                                f"obtain ⟨μ{t}, h{t}'⟩ := {nm}.ex (GF := GF) (Idx := Idx)")
            text = re.sub(rf'iapply h{t}\b', f"iapply {nm}.out _ h{t}'", text)
    if mode == 'const':
        for t, s, nm, sk in own:
            text = text.replace(f'  obtain ⟨μ{t}, h{t}⟩ := {s} (GF := GF)\n', '')
            text = re.sub(rf'iapply h{t}\b', f'iapply {sk}.spec', text)
            text = re.sub(rf'μ{t}\b', f'({sk}.fuel (GF := GF) (Idx := Idx))', text)
    return header + text + '\n\nend Lantana.HeapLang.Examples.HandoffClient\n'


K, mode = int(sys.argv[1]), sys.argv[2]
os.makedirs(out_dir, exist_ok=True)
path = os.path.join(out_dir, f'client_{mode}_{K}.lean')
open(path, 'w').write(gen(K, mode))
print(path)
