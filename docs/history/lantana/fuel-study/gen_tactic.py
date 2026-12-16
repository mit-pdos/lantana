#!/usr/bin/env python3
"""gen_tactic.py TACTIC K MODE [N] -- write build/tactic_TACTIC_MODE_K.lean: N calls (default 20)
of one closing tactic on a small goal, under K callee specs in the Lean context.

MODE: unfolded (the statements), named (irreducible constants `F_SPEC μ`), or
struct (a real `structure FLAG_SET_S (μ : Measure) : Prop`, the shape of xv6's interfaces).
The tactic `base` is the tactic-free baseline to subtract.
"""
import os, sys
out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'build')
header = '''import Sealed
import Std.Tactic.BVDecide

noncomputable section
namespace Bench
open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Flag (flagTk isFlag)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

structure FLAG_SET_S {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]
    [FairChoices Idx] (μ : Measure) : Prop where
  wp_set : ∀ (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (p : Parent) (K : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.set) #l) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&Flag.set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k }}}

theorem FLAG_SET_S.ex {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]
    [FairChoices Idx] : ∃ μ, FLAG_SET_S (GF := GF) (Idx := Idx) μ :=
  let ⟨μ, h⟩ := Flag.set_spec (GF := GF) (Idx := Idx); ⟨μ, ⟨h⟩⟩

'''
pool = [('Flag.init_spec', 'FLAG_INIT'), ('Flag.set_spec', 'FLAG_SET'),
        ('Flag.wait_spec', 'FLAG_WAIT'), ('Flag.init_thread_spec', 'FLAG_INIT_THREAD'),
        ('Flag.set_thread_spec', 'FLAG_SET_THREAD'), ('Handoff.send_spec', 'HANDOFF_SEND'),
        ('Handoff.receive_spec', 'HANDOFF_RECEIVE'), ('FlagStable.init_spec', 'FLAGST_INIT'),
        ('FlagStable.set_spec', 'FLAGST_SET'), ('FlagStable.wait_spec', 'FLAGST_WAIT'),
        ('FlagStable.init_thread_spec', 'FLAGST_INIT_THREAD'),
        ('FlagStable.set_thread_spec', 'FLAGST_SET_THREAD'), ('Nondet.nest_spec', 'NONDET_NEST'),
        ('Nondet.nondet_spec', 'NONDET_NONDET'), ('ExtendedInt.lwp_lt', 'EXTINT_LT')]
tacs = {
    'base':       'have : a ≤ b := Nat.le_of_lt h',
    'omega':      'have : a ≤ b := by omega',
    'simp':       'have : a + 0 = a := by simp',
    'simp_at':    'have : a + 0 < b := by have h2 := h; simp at h2 ⊢; exact h2',
    'simp_all':   'have : a + 0 = a := by simp_all',
    'decide':     'have : (3 : Nat) < 5 := by decide',
    'assumption': 'have : a < b := by assumption',
    'trivial':    'have : True := by trivial',
    'bv_decide':  'have : x &&& y = y &&& x := by bv_decide',
    'bv_omega':   'have : x.toNat < 2 ^ 64 := by bv_omega',
    'grind':      'have : a ≤ b := by grind',
    'subst':      'have : ∀ c, c = a → c < b := by intro c hc; subst hc; exact h',
    'cases':      'have : a = a := by cases a <;> rfl',
}


def gen(tac, K, mode, N):
    out = ['theorem bench {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]',
           '    [Handoff.HandoffG GF] [FairChoices Idx] (a b : Nat) (h : a < b)',
           '    (x y : BitVec 64) : ∃ μ : Measure, μ = μ := by']
    for n in range(K):
        s, nm = pool[n % len(pool)]
        if mode == 'unfolded':
            out.append(f'  obtain ⟨μX{n}, hX{n}⟩ := {s} (GF := GF) (Idx := Idx)')
        elif mode == 'named':
            out.append(f'  obtain ⟨μX{n}, hX{n}⟩ := {nm}.ex (GF := GF) (Idx := Idx)')
        elif mode == 'struct':
            out.append(f'  obtain ⟨μX{n}, hX{n}⟩ := FLAG_SET_S.ex (GF := GF) (Idx := Idx)')
    out += ['  ' + tacs[tac]] * N
    out.append('  exact ⟨0, rfl⟩')
    return header + '\n'.join(out) + '\n\nend Bench\n'


tac, K, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3]
N = int(sys.argv[4]) if len(sys.argv) > 4 else 20
os.makedirs(out_dir, exist_ok=True)
path = os.path.join(out_dir, f'tactic_{tac}_{mode}_{K}.lean')
open(path, 'w').write(gen(tac, K, mode, N))
print(path)
