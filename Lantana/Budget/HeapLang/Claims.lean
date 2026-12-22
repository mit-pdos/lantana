/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Claims
public import Lantana.Budget.HeapLang.Tactics

/-! # Claims paid by units

A triple claim whose precondition holds a unit of a depth for the bill of the thread, in place of
fuel of a measure, is known as a claim is (`Sig.known_intro_pure_step_triple`), from the proof of
its pure first step and of the reduct, where the proof has the cost that the unit pays in place
of the unit (`Budget.known_intro_pure_step_triple`). The introduction of a claim pays its first
step with no update before it, and a unit gives fuel only through one (`Budget.pay`): the claim
is known at the cost, then at the unit by consequence.

A family of claims paid by units is known together by coinduction with
`Sig.known_cofix_map_bupd_pure_step_triple`, the update being `Budget.pay`
(`Task.Budgeted.knownRuns_cofix`).

## Main statements
`Budget.known_intro_pure_step_triple` -/

@[expose] public noncomputable section

namespace Lantana.Budget
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana.Formula Lantana.Model Lantana.HeapLang
open Iris.ProgramLogic.ToVal (ofVal)
open Iris.ProgramLogic.Language.Notation

section Claims
variable {S : Sig}

/-- `Sig.known_intro_pure_step_triple` at a claim paid by a unit: the triple claim whose
precondition is the bill `D` of the thread, a unit of the depth `d` for it and `p` is known from
the proof of its pure first step with the cost `κ`, below `d`, in place of the unit. The
introduction pays the step with no update before it, and a unit gives fuel only through one
(`Budget.pay`): the claim is known at the cost, then at the unit. -/
theorem known_intro_pure_step_triple {E : NSet Name} {e e' : Exp} {D : OblIds} {L : Layer}
    {d : Depth} (κ : Cost) (hκ : κ.Below d) {p : ThreadId → S.Code}
    {q : ThreadId → Val → S.Code} {P : ThreadId → S.Know → S.iProp}
    {Q : ThreadId → Val → S.Know → S.iProp} [∀ i, (p i).Means (P i)]
    [∀ i v, (q i v).Means (Q i v)] {R : S.iProp}
    (hR : ∀ G [S.Generated G] (C : List ECtxItem) (i : ThreadId)
      {r g : LConf S.Base S.GF Exp Val → S.iProp},
      ⊢ ∀ Φ, R ∗ (thCarriers i D ∗ paid D L κ ∗ P i G) -∗
        (∀ v, threadExpr i C (ofVal v) ∗ Q i v G -∗ Φ v) -∗
        ∃ D' W, stepPre i D' W ∗
          (threadExpr i C e' ∗ stepPost i D' W -∗ S.glwpAt G r g i E e' Φ))
    (hstep : e -ᵖ-> e' := by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ S.knownTriple S.known E e (fun i => code(thCarriers i D ∗ unit D L d ∗ p i)) q := by
  refine (Sig.known_intro_pure_step_triple (p := fun i => code(thCarriers i D ∗ paid D L κ ∗ p i))
    (q := q) hR hstep).trans (emp_sep.2.trans (wand_elim
      (Sig.known_consequence_triple fun G _ i => ?_)))
  iintro ⟨-, HD, HB, HP⟩
  imod pay κ hκ $$ HB with HB
  imodintro
  iframe HD HB HP
  iintro %v HQ
  imodintro
  iexact HQ

end Claims

end Lantana.Budget

end
