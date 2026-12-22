/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticLemmas

/-! # HeapLang: the lemmas of the tactics of the heap and of fork

The lemmas by which the tactics of `Lantana/HeapLang/TacticsHeap.lean` take an atomic step of
thread `i` at the subexpression `e'` of `e = fill K e'` in evaluation position, in a goal
`glwp β d J r g i E e Φ` with the token `threadExpr i C e`. A step binds `e'` guarded, applies
the law of the step at the token `threadExpr i (K ++ C) e'`, pays with the bill `thCarriers i D`
and one unit of its fuel, observes no witness, and continues at the hypotheses `g g` with the
bill, the rest of the fuel, the token at `fill K w` and what the law gives back
(`tac_lwp_atomic`); a step that observes a witness takes its layer and gives back its credit
(`tac_lwp_atomic_wit`). Allocation gives back a fresh location (`tac_lwp_alloc`). Fork moves the
children `K'` of the thread into the forked thread, whose goal is the premise `∀ j, …`
(`tac_lwp_fork`). A pure step given by its own instance of `PureExec` at a subexpression in
evaluation position, as the β-step of a function whose name stays folded, is `tac_lwp_step_at`.

## Main statements
`tac_lwp_atomic`, `tac_lwp_atomic_wit`, `tac_lwp_alloc`, `tac_lwp_fork`, `tac_lwp_step_at` -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana.Model
open Iris.ProgramLogic (toVal fill EctxItemLanguage)
open Iris.ProgramLogic.Language (PureExec)
open Iris.ProgramLogic.ToVal (ofVal)
open Lantana.HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- One unit of the fuel `m + 1` of the bill `D` and the bill make the precondition of a step that
observes no witness; the rest of the fuel is `m`. -/
theorem stepPre_of_fuels (i : ThreadId) (D : OblIds) (m : Nat) :
    thCarriers i D ⊢ Obl.fuels D ((m + 1 : Nat) : Measure) -∗
      (stepPre i D ∅ ∗ Obl.fuels D (m : Measure) : iProp B GF) := by
  iintro HD HF
  rw [Nat.add_comm m 1]
  icases Obl.fuels_add 1 m D $$ HF with ⟨HF, HFm⟩
  iframe HFm
  iapply stepPre_nil $$ HD HF

variable [HeapLangIn B] [ThreadMapIn B] [TraceIn Exp State Empty B] {U : Type 3 → Type 3}
  [InvIn GF U] [FairChoices Idx]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Val} {r g : LConf B GF Exp Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {C : List ECtxItem} {Φ : Val → iProp B GF}

/-- The atomic step of the subexpression `e'` of `e = fill K e'`, not a value, by its law
`hlaw`: its precondition `P` beside the token and the bill, its postcondition `Q` beside the
token at the value `w` and the bill; the continuation at `g g`. -/
theorem tac_lwp_atomic (e' : Exp) {e : Exp} {K : List ECtxItem} [h : InCtx e' e K]
    (he : toVal e' = none) {P Q : iProp B GF} {w : Val} {D : OblIds} {m : Nat}
    (hlaw : ∀ Ψ : Val → iProp B GF, ⊢ threadExpr i (K ++ C) e' ∗ stepPre i D ∅ ∗ P -∗
      (threadExpr i (K ++ C) (ofVal w) ∗ stepPost i D ∅ ∗ Q -∗ Ψ w) -∗
      glwp β d J ⊥ g i E e' Ψ) :
    threadExpr i C e ⊢ thCarriers i D -∗ Obl.fuels D ((m + 1 : Nat) : Measure) -∗ P -∗
      (thCarriers i D -∗ Obl.fuels D (m : Measure) -∗ threadExpr i C (fill K (ofVal w)) -∗
        Q -∗ glwp β d J g g i E (fill K (ofVal w)) Φ) -∗
      glwp β d J r g i E e Φ := by
  iintro HT HD HF HP H
  iapply tac_lwp_bind_guarded e' he $$ HT
  iintro HT
  icases stepPre_of_fuels i D m $$ HD HF with ⟨Hpre, HF⟩
  iapply hlaw $$ [HT Hpre HP]
  · iframe
  iintro ⟨HT, ⟨HD, -⟩, HQ⟩
  rw [threadExpr_append_ofVal]
  iapply H $$ HD HF HT HQ

/-- The atomic step of `tac_lwp_atomic` that observes the witness `k`: its layer is taken beside
the bill and the fuel, and the continuation gets its credit, or `k` discharged. -/
theorem tac_lwp_atomic_wit (e' : Exp) {e : Exp} {K : List ECtxItem} [h : InCtx e' e K]
    (he : toVal e' = none) {P Q : iProp B GF} {w : Val} {D : OblIds} {m : Nat} {k : OblId}
    {ℓ : Layer}
    (hlaw : ∀ Ψ : Val → iProp B GF, ⊢ threadExpr i (K ++ C) e' ∗ stepPre i D {k} ∗ P -∗
      (threadExpr i (K ++ C) (ofVal w) ∗ stepPost i D {k} ∗ Q -∗ Ψ w) -∗
      glwp β d J ⊥ g i E e' Ψ) :
    threadExpr i C e ⊢ thCarriers i D -∗ Obl.fuels D ((m + 1 : Nat) : Measure) -∗
      Wit.layer k ℓ -∗ P -∗
      (thCarriers i D -∗ Obl.fuels D (m : Measure) -∗ threadExpr i C (fill K (ofVal w)) -∗
        Q -∗ (Wit.cred k 1 ∨ Obl.discharged k) -∗ glwp β d J g g i E (fill K (ofVal w)) Φ) -∗
      glwp β d J r g i E e Φ := by
  iintro HT HD HF Hk HP H
  iapply tac_lwp_bind_guarded e' he $$ HT
  iintro HT
  rw [Nat.add_comm m 1]
  icases Obl.fuels_add 1 m D $$ HF with ⟨HF1, HF⟩
  ihave Hpre := stepPre_wit i D k ℓ $$ HD HF1 Hk
  iapply hlaw $$ [HT Hpre HP]
  · iframe
  iintro ⟨HT, ⟨HD, HW⟩, HQ⟩
  rw [threadExpr_append_ofVal]
  ihave HW := Wit.creds_singleton k $$ HW
  iapply H $$ HD HF HT HQ HW

/-- The allocation of one cell holding `v` at the subexpression `ref(v)` of `e`: the
continuation takes the fresh location `l` with `l ↦ v`, at `g g`. -/
theorem tac_lwp_alloc (v : Val) {e : Exp} {K : List ECtxItem} [h : InCtx hl(ref(v(&v))) e K]
    {D : OblIds} {m : Nat} :
    threadExpr i C e ⊢ thCarriers i D -∗ Obl.fuels D ((m + 1 : Nat) : Measure) -∗
      (∀ l : Loc, thCarriers i D -∗ Obl.fuels D (m : Measure) -∗
        threadExpr i C (fill K hl(#l)) -∗ l ↦ v -∗ glwp β d J g g i E (fill K hl(#l)) Φ) -∗
      glwp β d J r g i E e Φ := by
  iintro HT HD HF H
  iapply tac_lwp_bind_guarded hl(ref(v(&v))) rfl $$ HT
  iintro HT
  icases stepPre_of_fuels i D m $$ HD HF with ⟨Hpre, HF⟩
  iapply glwp_alloc v $$ [HT Hpre]
  · iframe
  iintro %l ⟨HT, ⟨HD, -⟩, Hl⟩
  rw [show hl(#l) = (ofVal hl_val(#l) : Exp) from rfl, threadExpr_append_ofVal]
  iapply H $$ %l HD HF HT Hl

/-- Fork at the subexpression `fork(ef)` of `e`: the children `K'` of the thread, with one unit
of fuel each, move into the forked thread `j` as its children and its bill; the goal of `j` is
the premise, at the full mask and the hypotheses `g g`, and the parent continues with the bill
and the children `D \ K'`. -/
theorem tac_lwp_fork (ef : Exp) {e : Exp} {K : List ECtxItem} [h : InCtx hl(fork(&ef)) e K]
    (K' : OblIds) {D : OblIds} (hK : K' ⊆ D) {m : Nat} :
    threadExpr i C e ⊢ thCarriers i D -∗ Obl.fuels D ((m + 1 : Nat) : Measure) -∗
      thKids i D -∗ Obl.fuels K' 1 -∗
      (∀ j : ThreadId, threadExpr j [] ef -∗ thActive j -∗ thKids j K' -∗ thCarriers j K' -∗
        glwp β d J g g j ⊤ ef (lwp.liftTerm j fun _ _ => iprop(True))) -∗
      (thCarriers i (D \ K') -∗ Obl.fuels D (m : Measure) -∗ thKids i (D \ K') -∗
        threadExpr i C (fill K hl(#())) -∗ glwp β d J g g i E (fill K hl(#())) Φ) -∗
      glwp β d J r g i E e Φ := by
  iintro HT HD HF HK HFK Hj H
  iapply tac_lwp_bind_guarded hl(fork(&ef)) rfl $$ HT
  iintro HT
  icases stepPre_of_fuels i D m $$ HD HF with ⟨Hpre, HF⟩
  iapply glwp_fork K' iprop(∀ j : ThreadId, threadExpr j [] ef -∗ thActive j -∗ thKids j K' -∗
      thCarriers j K' -∗ glwp β d J g g j ⊤ ef (lwp.liftTerm j fun _ _ => iprop(True))) ef hK
    $$ [] [HT Hpre HK HFK Hj]
  · iintro %j ⟨HTj, HAj, HKj, HDj, Hj⟩
    iapply Hj $$ HTj HAj HKj HDj
  · iframe
  iintro ⟨HT, ⟨HD, -⟩, HK⟩
  rw [show hl(#()) = (ofVal hl_val(#()) : Exp) from rfl, threadExpr_append_ofVal]
  iapply H $$ HD HF HK HT

/-- The pure step `hpe` of the subexpression `e₁` of `e = fill K e₁`, given by its instance, under
`φ`, with one unit of the fuel `m + 1` of the bill `D`. -/
theorem tac_lwp_step_at (e₁ : Exp) {e₂ e : Exp} {K : List ECtxItem} [h : InCtx e₁ e K]
    {φ : Prop} (hpe : PureExec φ 1 e₁ e₂) (hφ : φ) {D : OblIds} {m : Nat} :
    threadExpr i C e ⊢ thCarriers i D -∗ Obl.fuels D ((m + 1 : Nat) : Measure) -∗
      (thCarriers i D -∗ Obl.fuels D (m : Measure) -∗ threadExpr i C (fill K e₂) -∗
        mupd β d E E (glwp β d J g g i E (fill K e₂) Φ)) -∗
      glwp β d J r g i E e Φ := by
  obtain ⟨rfl⟩ := h
  haveI : PureExecCtx φ 1 (fill K e₁) (fill K e₂) :=
    ⟨Iris.ProgramLogic.Language.pureExec_fill (fill K) hpe⟩
  exact tac_lwp_step hφ

end Lantana.HeapLang

end
