/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Nondet
public import Lantana.Budget.HeapLang.Examples.Flag

/-! # Nested waits to a nondeterministic depth, with units

`nest x n` and `nondet` of `Lantana.HeapLang.Examples.Nondet` against the specifications of
`Flag.Budgeted`.  `nest x n` holds with funds at the layers from `2 n` up, and `nondet` with funds
at the layers from `ω` up.  The flag of a pass of `nest` is at the odd layer below `2 n`, and its
obligation pays the forked thread that sets it, with funds at the even layer below
(`Budget.gas_part_unit`).  See `docs/budget.md`, §8. -/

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

/-- `nest x n` sets the flag `x`, whose obligation `k` is a child of the running thread, with
funds at the layers from `2 n` up: the nested flags are at the odd layers below `2 n`. -/
theorem nest_spec (L : Layer) (lc : Fuel) (i : ThreadId) (x : Loc) (n : Int)
    (hL : ofNat (2 * n.toNat) ≤ L) (G : OblIds) (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&nest) #x #n) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L nestDepth ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗
          flagTk x k ∗ isFlag x k ℓ }}}
        hl(v(&nest) #x #n) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  generalize hm : n.toNat = m at hL
  induction m generalizing L lc i x n G k ℓ C with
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
    iapply Flag.Budgeted.set_thread_spec L lc i x G k ℓ C $$ [HT HK HG HB Hkk Htk] HΦ
    iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag
  | succ m IH =>
    have hj : (ofNat (2 * m) : Layer) < ofNat (2 * m + 1) :=
      Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (by omega)
    have hf : (ofNat (2 * m + 1) : Layer) < L :=
      Ordinals.Ordinal.lt_of_lt_of_le (Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (by omega)) hL
    have hjL : (ofNat (2 * m) : Layer) ≤ L :=
      Ordinals.Ordinal.le_of_lt (Ordinals.Ordinal.lt_trans hj hf)
    iintro %Φ !> ⟨HT, HK, HG, HB, %hk, Hkk, Htk, #Hflag⟩ HΦ
    imod Budget.enter $$ HB with HGas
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
    iapply Flag.Budgeted.init_thread_spec L 0 i G (ofNat (2 * m + 1)) _ $$ [HT HK HG HB]
    · iframe
    iintro %y %k₀ ⟨HT, -, %hk₀, HK, HG, Hkk₀, Hf₀, Htk₀, #Hflag₀⟩
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    imod Budget.gas_part_unit hj k₀ (Depth.above [nestDepth]) $$ Hf₀ HGas with ⟨HGas, HGk, HUk⟩
    gas_step
    gas_step
    lwp_expr_simp
    lwp_bind hl(fork(v(&nest) #y (#n - #1))) HT
    have hsub : ({k₀} : OblIds) ⊆ G.insert k₀ := fun z hz => by
      rw [Iris.Std.LawfulSet.mem_singleton] at hz
      subst hz
      exact Std.ExtTreeSet.mem_insert_self
    gas_unit HU at ofNat (2 * m)
    imod Budget.unit_fork_step hsub _ $$ HU with ⟨HF, Hmv⟩
    iapply lwp_fork (o := 0) (G := G.insert k₀) (R := ∅) {k₀}
      iprop(oblKids k₀ ∅ ∗ Budget.unit {k₀} (ofNat (2 * m)) (Depth.above [nestDepth]) ∗
        flagTk y k₀)
      hl(v(&nest) #y (#n - #1)) hsub $$ [] [HT HK HG HF Hmv Hkk₀ HUk Htk₀]
    · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Hkk₀, HUk, Htk₀⟩ HΦ'
      imod Budget.enter $$ HUk with HGasj
      gas_step
      gas_unit HBj : nestDepth
      iapply lwp_mupd
      iapply IH (L := ofNat (2 * m)) (lc := 0) (i := j) (x := y) (n := n - 1) (G := {k₀})
        (k := k₀) (ℓ := ofNat (2 * m + 1)) (C := []) (hm := by omega)
        (hL := Ordinals.Ordinal.le_rfl) $$ [HTj HKj HGj Hkk₀ Htk₀ HBj]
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
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    gas_step
    lwp_expr_simp
    lwp_bind hl(v(&Flag.wait) #y) HT
    gas_unit HW : Flag.Budgeted.waitDepth
    iapply Flag.Budgeted.wait_spec L 0 i y G k₀ (ofNat (2 * m + 1)) hf _ $$ [HT HG HW]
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
    iapply Flag.Budgeted.set_thread_spec L lc i x G k ℓ C $$ [HT HK HG HB Hkk Htk] HΦ
    iframe
    isplitl
    · ipureintro
      exact hk
    · iexact Hflag

/-- `nondet` terminates with `1`, by a thread with no fair choice, with funds at the layers from
`ω` up: the layers of `nest` are below `2 n + 2` for the chosen `n`. -/
theorem nondet_spec (L : Layer) (hL : ω ≤ L) (i : ThreadId) (G : OblIds) (C : List ECtxItem)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&nondet) #()) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L nondetDepth }}}
        hl(v(&nondet) #()) @ i
      l{{{ (r : Val), RET r; threadExpr i C hl(&r) ∗ ⌜r = v1⌝ }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold nondet
  gas_step
  lwp_expr_simp
  lwp_bind Exp.chooseNat HT
  gas_fuel HF1
  iapply lwp_chooseNat (o := 0) (G := G) (R := ∅) hi $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨-, HG, -⟩⟩
  have hj : (ofNat (2 * n) : Layer) < ofNat (2 * n + 1) :=
    Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (by omega)
  have hf : (ofNat (2 * n + 1) : Layer) < L :=
    Ordinals.Ordinal.lt_of_lt_of_le (Ordinals.Ordinal.ofNat_lt_omega _) hL
  have hjL : (ofNat (2 * n) : Layer) ≤ L :=
    Ordinals.Ordinal.le_of_lt (Ordinals.Ordinal.lt_trans hj hf)
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  gas_unit HB : Flag.Budgeted.initDepth
  iapply Flag.Budgeted.init_thread_spec L 0 i G (ofNat (2 * n + 1)) _ $$ [HT HK HG HB]
  · iframe
  iintro %x %k ⟨HT, -, %hk, HK, HG, Hkk, Hf, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  imod Budget.gas_part_unit hj k nestDepth $$ Hf HGas with ⟨HGas, HGk, HUk⟩
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(fork(v(&nest) #x #(n : Int))) HT
  have hsub : ({k} : OblIds) ⊆ G.insert k := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  gas_unit HU at ofNat (2 * n)
  imod Budget.unit_fork_step hsub _ $$ HU with ⟨HF, Hmv⟩
  iapply lwp_fork (o := 0) (G := G.insert k) (R := ∅) {k}
    iprop(oblKids k ∅ ∗ Budget.unit {k} (ofNat (2 * n)) nestDepth ∗ flagTk x k)
    hl(v(&nest) #x #(n : Int)) hsub $$ [] [HT HK HG HF Hmv Hkk HUk Htk]
  · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Hkk, HUk, Htk⟩ HΦ'
    iapply lwp_mupd
    iapply nest_spec (ofNat (2 * n)) 0 j x n
      (Ordinals.Ordinal.ofNat_le_ofNat_iff.mpr (by omega)) {k} k (ofNat (2 * n + 1)) []
      $$ [HTj HKj HGj Hkk Htk HUk]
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
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  gas_unit HW : Flag.Budgeted.waitDepth
  iapply Flag.Budgeted.wait_spec L 0 i x G k (ofNat (2 * n + 1)) hf C $$ [HT HG HW]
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
