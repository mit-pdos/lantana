/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Nondet
public import Lantana.Budget.HeapLang.Examples.Flag

/-! # Nested waits to a nondeterministic depth, with units

`nest x n` and `nondet` of `Lantana.HeapLang.Examples.Nondet` against the specifications of
`Flag.Budgeted`.  `nest x n` holds at the wait levels from `n` up, and `nondet` at the wait levels
from `ω` up.  Each new flag is of a wait level below the caller's, and its seed pays the forked
thread that sets it (`Budget.gas_insert_unit`).
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Nondet.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag v1)
open Ordinals.Ordinal (ofNat)
open scoped Ordinals.Ordinal

/-- The depth of `nest`, which calls `Flag.init`, `Flag.wait` and `Flag.set`. -/
abbrev nestDepth : Depth :=
  Depth.above [Flag.Budgeted.initDepth, Flag.Budgeted.waitDepth, Flag.Budgeted.setDepth]

/-- The depth of `nondet`, which calls `Flag.init` and `Flag.wait`. -/
abbrev nondetDepth : Depth := Depth.above [Flag.Budgeted.initDepth, Flag.Budgeted.waitDepth]

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

/-- `nest x n` sets the flag `x`, whose obligation `k` is a child of the running thread, at the
wait levels from `n` up: the nested flags are of the levels below `n`. -/
theorem nest_spec (w : WaitLevel) (lc : Fuel) (i : ThreadId) (x : Loc) (n : Int)
    (hw : ofNat n.toNat ≤ w) (G : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&nest) #x #n) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G w nestDepth ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          flagTk x k ∗ isFlag x k ℓ }}}
        hl(v(&nest) #x #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  generalize hm : n.toNat = m at hw
  induction m generalizing w lc i x n G k ℓ C with
  | zero =>
    iintro %Φ !> ⟨HT, HK, HG, HB, %hk, Hkk, Htk, #Hflag⟩ HΦ
    imod Budget.enter $$ HB with HGas
    unfold nest
    gas_step
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    gas_step
    rw [decide_eq_true (by omega : n ≤ 0)]
    gas_step
    gas_unit HB : Flag.Budgeted.setDepth
    iapply Flag.Budgeted.set_thread_spec w lc i x G k ℓ C $$ [HT HK HG HB Hkk Htk] HΦ
    iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag
  | succ m IH =>
    have hv : (ofNat m : WaitLevel) < w :=
      Ordinals.Ordinal.lt_of_lt_of_le
        (Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (Nat.lt_succ_self m)) hw
    iintro %Φ !> ⟨HT, HK, HG, HB, %hk, Hkk, Htk, #Hflag⟩ HΦ
    imod Budget.enter_keep (d := Flag.Budgeted.waitDepth) (by depth_lt) $$ HB with ⟨HW, HGas⟩
    imod Budget.gas_waitLevel_mono (Ordinals.Ordinal.le_of_lt hv) _ _ $$ HGas with HGas
    unfold nest
    gas_step
    lwp_expr_simp
    rw [← nest.eq_1]
    gas_step
    gas_step
    lwp_expr_simp
    gas_step
    rw [decide_eq_false (by omega : ¬ n ≤ 0)]
    gas_step
    lwp_bind hl(v(&Flag.init) #()) HT
    gas_unit HB : Flag.Budgeted.initDepth
    iapply Flag.Budgeted.init_thread_spec (ofNat m) 0 i G (WaitLevel.oblLayer (ofNat m)) _
      $$ [HT HK HG HB]
    · iframe
    iintro %y %k₀ ⟨HT, -, %hk₀, HK, HG, Hkk₀, Hf₀, Htk₀, #Hflag₀⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    imod Budget.gas_insert_unit (WaitLevel.fundLayer_lt_oblLayer Ordinals.Ordinal.le_rfl) k₀ _ _
      (Depth.above [nestDepth]) $$ Hf₀ HGas with ⟨HGas, HUk⟩
    gas_step
    gas_step
    lwp_expr_simp
    lwp_bind hl(fork(v(&nest) #y (#n - #1))) HT
    have hsub : ({k₀} : OblIds) ⊆ G.insert k₀ := fun z hz => by
      rw [Iris.Std.LawfulSet.mem_singleton] at hz
      subst hz
      exact Std.ExtTreeSet.mem_insert_self
    gas_unit HU
    imod Budget.unit_fork_step hsub _ $$ HU with ⟨HF, Hmv⟩
    iapply lwp_fork (o := 0) (G := G.insert k₀) (R := ∅) {k₀}
      iprop(oblKids k₀ ∅ ∗ Budget.unit {k₀} (ofNat m) (Depth.above [nestDepth]) ∗ flagTk y k₀)
      hl(v(&nest) #y (#n - #1)) hsub $$ [] [HT HK HG HF Hmv Hkk₀ HUk Htk₀]
    · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Hkk₀, HUk, Htk₀⟩ HΦ'
      imod Budget.enter $$ HUk with HGasj
      gas_step
      gas_unit HBj : nestDepth
      iapply lwp_mupd
      iapply IH (w := ofNat m) (lc := 0) (i := j) (x := y) (n := n - 1) (G := {k₀}) (k := k₀)
        (ℓ := WaitLevel.oblLayer (ofNat m)) (C := []) (hm := by omega)
        (hw := Ordinals.Ordinal.le_rfl) $$ [HTj HKj HGj Hkk₀ Htk₀ HBj]
      · iframe HTj HKj HGj Hkk₀ Htk₀ HBj
        isplitl
        · ipureintro
          exact Iris.Std.LawfulSet.mem_singleton.mpr rfl
        · iexact Hflag₀
      iintro ⟨-, -, HKj, -, -⟩
      imod Th.terminate ⊤ j $$ HAj [HKj] with #Hdone
      · iapply Par.kids_congr _ $$ HKj
        intro z
        simp only [Std.ExtTreeSet.mem_erase, Iris.Std.LawfulSet.mem_singleton,
          Std.ExtTreeSet.not_mem_empty]
        grind
      imodintro
      iapply HΦ'
      unfold lwp.liftTerm
      isplitl
      · iexact Hdone
      · ipureintro
        trivial
    · iframe HT HK Hkk₀ HUk Htk₀ Hmv
      iapply stepPre_nil $$ HG HF
    iintro ⟨HT, ⟨-, HG, -⟩, HK⟩
    have hdiff : ∀ z, z ∈ G.insert k₀ \ {k₀} ↔ z ∈ G := by
      intro z
      simp only [Std.ExtTreeSet.mem_diff_iff, Std.ExtTreeSet.mem_insert, Nat.compare_eq_eq,
        Iris.Std.LawfulSet.mem_singleton]
      grind
    ihave HG := Th.carriers_congr hdiff $$ HG
    ihave HK := Par.kids_congr hdiff $$ HK
    ihave HGas := Budget.gas_subset _ _ (B := G)
      (fun z hz => Std.ExtTreeSet.mem_insert.mpr (Or.inr hz)) $$ HGas
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    lwp_bind hl(v(&Flag.wait) #y) HT
    iapply Flag.Budgeted.wait_spec w 0 i y G k₀ (WaitLevel.oblLayer (ofNat m))
      (WaitLevel.oblLayer_lt_fundLayer hv) _ $$ [HT HG HW]
    · iframe
      iexact Hflag₀
    iintro ⟨HT, -, HG, -⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    unfold v1
    gas_step
    gas_step
    lwp_expr_simp
    gas_unit HB : Flag.Budgeted.setDepth
    iapply Flag.Budgeted.set_thread_spec (ofNat m) lc i x G k ℓ C $$ [HT HK HG HB Hkk Htk] HΦ
    iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag

/-- `nondet` terminates with `1`, by a thread with no fair choice, at the wait levels from `ω`
up: the level of `nest` is the chosen `n`. -/
theorem nondet_spec (w : WaitLevel) (hw : ω ≤ w) (i : ThreadId) (G : OblIds) (C : List ECtxItem)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&nondet) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G w nondetDepth }}}
        hl(v(&nondet) #()) @ i
      l{{{ (r : Val), RET r; threadExpr i C hl(&r) ∗ ⌜r = v1⌝ }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB⟩ HΦ
  imod Budget.enter_keep (d := Flag.Budgeted.waitDepth) (by depth_lt) $$ HB with ⟨HW, HGas⟩
  unfold nondet
  gas_step
  lwp_expr_simp
  lwp_bind Exp.chooseNat HT
  gas_fuel HF1
  iapply lwp_chooseNat (o := 0) (G := G) (R := ∅) hi $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨-, HG, -⟩⟩
  have hv : (ofNat (n : Int).toNat : WaitLevel) < w :=
    Ordinals.Ordinal.lt_of_lt_of_le (Ordinals.Ordinal.ofNat_lt_omega _) hw
  imod Budget.gas_waitLevel_mono (Ordinals.Ordinal.le_of_lt hv) _ _ $$ HGas with HGas
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  gas_unit HB : Flag.Budgeted.initDepth
  iapply Flag.Budgeted.init_thread_spec (ofNat (n : Int).toNat) 0 i G
    (WaitLevel.oblLayer (ofNat (n : Int).toNat)) _ $$ [HT HK HG HB]
  · iframe
  iintro %x %k ⟨HT, -, %hk, HK, HG, Hkk, Hf, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  imod Budget.gas_insert_unit (WaitLevel.fundLayer_lt_oblLayer Ordinals.Ordinal.le_rfl) k _ _
    nestDepth $$ Hf HGas with ⟨HGas, HUk⟩
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(fork(v(&nest) #x #(n : Int))) HT
  have hsub : ({k} : OblIds) ⊆ G.insert k := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  gas_unit HU
  imod Budget.unit_fork_step hsub _ $$ HU with ⟨HF, Hmv⟩
  iapply lwp_fork (o := 0) (G := G.insert k) (R := ∅) {k}
    iprop(oblKids k ∅ ∗ Budget.unit {k} (ofNat (n : Int).toNat) nestDepth ∗ flagTk x k)
    hl(v(&nest) #x #(n : Int)) hsub $$ [] [HT HK HG HF Hmv Hkk HUk Htk]
  · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Hkk, HUk, Htk⟩ HΦ'
    iapply lwp_mupd
    iapply nest_spec (ofNat (n : Int).toNat) 0 j x n Ordinals.Ordinal.le_rfl {k} k
      (WaitLevel.oblLayer (ofNat (n : Int).toNat)) [] $$ [HTj HKj HGj Hkk Htk HUk]
    · iframe HTj HKj HGj Hkk Htk HUk
      isplitl
      · ipureintro
        exact Iris.Std.LawfulSet.mem_singleton.mpr rfl
      · iexact Hflag
    iintro ⟨-, -, HKj, -, -⟩
    imod Th.terminate ⊤ j $$ HAj [HKj] with #Hdone
    · iapply Par.kids_congr _ $$ HKj
      intro z
      simp only [Std.ExtTreeSet.mem_erase, Iris.Std.LawfulSet.mem_singleton,
        Std.ExtTreeSet.not_mem_empty]
      grind
    imodintro
    iapply HΦ'
    unfold lwp.liftTerm
    isplitl
    · iexact Hdone
    · ipureintro
      trivial
  · iframe HT HK Hkk HUk Htk Hmv
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨-, HG, -⟩, -⟩
  ihave HG := Th.carriers_congr (B := G) ?_ $$ HG
  · intro z
    simp only [Std.ExtTreeSet.mem_diff_iff, Std.ExtTreeSet.mem_insert, Nat.compare_eq_eq,
      Iris.Std.LawfulSet.mem_singleton]
    grind
  ihave HGas := Budget.gas_subset _ _ (B := G)
    (fun z hz => Std.ExtTreeSet.mem_insert.mpr (Or.inr hz)) $$ HGas
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  iapply Flag.Budgeted.wait_spec w 0 i x G k (WaitLevel.oblLayer (ofNat (n : Int).toNat))
    (WaitLevel.oblLayer_lt_fundLayer hv) C $$ [HT HG HW]
  · iframe
    iexact Hflag
  iintro ⟨HT, -, -, -⟩
  iapply HΦ $$ %v1
  unfold v1
  iframe
  ipureintro
  trivial

end Specs

end Lantana.HeapLang.Examples.Nondet.Budgeted
