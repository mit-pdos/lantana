/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Based on Iris-Lean's `Iris.ProgramLogic.EctxLifting`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Fernando Leal
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.ProgramLogic.WeakestPre.PureSteps

/-! # Lifting lemmas for languages with evaluation contexts

The lifting lemmas of `Lantana.ProgramLogic.WeakestPre.Lifting` and
`Lantana.ProgramLogic.WeakestPre.PureSteps` with base steps and base reducibility, for an
Iris-Lean `EctxLanguage`; the bind rule for an evaluation context is `glwp_bind`, whose context
instance the language gives. After Iris-Lean's `Iris.ProgramLogic.EctxLifting`; see
`docs/program-logic.md`, §3.

## Main statements
`glwp_lift_base_step`, `glwp_lift_atomic_base_step`, `glwp_lift_atomic_base_step_no_fork`,
`glwp_lift_pure_det_base_step_no_fork` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal BaseStep EctxLanguage)
open Iris.ProgramLogic.BaseStep (baseStep)
open Iris.ProgramLogic.EvContext (fill)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [EctxLanguage Expr Ectx State Event Val]
  [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E E₁ E₂ : NSet Name} {e₁ : Expr} {Φ : Val → iProp B GF}

/-- A step of a base redex that grants nothing, over the state interpretation. -/
theorem glwp_lift_base_step (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜tp[i]? = some (fill K e₁)⌝ → stateInterp σ₁ es tp -∗ fupd β d E ∅ iprop(
        ⌜BaseStep.Reducible (e₁, σ₁)⌝ ∗
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜baseStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i D -∗ Wit.creds R -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d ∅ E iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                mupd β d E E iprop(glwp β d J g g i E e₂ Φ ∗
                  [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                    (lwp.liftTerm (tp.length + j) L.forkPost)))))))
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro H
  iapply glwp_lift_step_si he hkeep
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hi Hs with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact EctxLanguage.primStep_reducible_of_baseStep_reducible hred
  icases H with ⟨%D, HD, HF, %R, HR, H⟩
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  iapply H $$ %es' %e₂ %σ₂ %efs
    %(EctxLanguage.baseStep_of_primStep_of_baseStep_reducible hred hstep)

/-- An atomic step of a base redex that grants nothing: the thread reaches a value. -/
theorem glwp_lift_atomic_base_step (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜tp[i]? = some (fill K e₁)⌝ → stateInterp σ₁ es tp -∗ fupd β d E₁ E₂ iprop(
        ⌜BaseStep.Reducible (e₁, σ₁)⌝ ∗
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜baseStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i D -∗ Wit.creds R -∗
              ([∗list] j ∈ List.range efs.length,
                thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗
                  thCarriers (tp.length + j) ∅) -∗
              fupd β d E₂ E₁ iprop(stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
                mupd β d E₁ E₁ iprop((∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
                  [∗list] j ↦ ef ∈ efs, glwp β d J g g (tp.length + j) ⊤ ef
                    (lwp.liftTerm (tp.length + j) L.forkPost)))))))
      ⊢ glwp β d J r g i E₁ e₁ Φ := by
  iintro H
  iapply glwp_lift_atomic_step he hkeep
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hi Hs with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact EctxLanguage.primStep_reducible_of_baseStep_reducible hred
  icases H with ⟨%D, HD, HF, %R, HR, H⟩
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  iapply H $$ %es' %e₂ %σ₂ %efs
    %(EctxLanguage.baseStep_of_primStep_of_baseStep_reducible hred hstep)

/-- An atomic step of a base redex that forks no thread and grants nothing. -/
theorem glwp_lift_atomic_base_step_no_fork (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜tp[i]? = some (fill K e₁)⌝ → stateInterp σ₁ es tp -∗ fupd β d E₁ E₂ iprop(
        ⌜BaseStep.Reducible (e₁, σ₁)⌝ ∗
        ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜baseStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ -∗ fupd β d ∅ ∅ iprop(
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i D -∗ Wit.creds R -∗
              fupd β d E₂ E₁ iprop(⌜efs = []⌝ ∗ stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂)) ∗
                ∃ v, ⌜toVal e₂ = some v⌝ ∗ mupd β d E₁ E₁ (Φ v))))))
      ⊢ glwp β d J r g i E₁ e₁ Φ := by
  iintro H
  iapply glwp_lift_atomic_base_step he hkeep
  iintro %K %σ₁ %es %tp %hi Hs
  imod H $$ %K %σ₁ %es %tp %hi Hs with ⟨%hred, %D, HD, HF, %R, HR, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hu, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hu
  iintro HD HW -
  ispecialize H $$ HD HW
  imod H with ⟨%hefs, Hs, %v, %hv, HΦ⟩
  subst hefs
  rw [List.append_nil]
  imodintro
  iframe Hs
  imod HΦ
  imodintro
  isplitl
  · iexists v
    iframe HΦ
    ipureintro
    exact hv
  · iempintro

/-- A pure deterministic base step that forks no thread and grants nothing. -/
theorem glwp_lift_pure_det_base_step_no_fork [Inhabited State] {ς : ThreadId → Expr → iProp B GF}
    [PureExecSI ς i] (E' : NSet Name) {e₂ : Expr} (hkeep : KeepsCrashed i e₁)
    (hng : NeverGranted (Idx := Idx) i e₁) (hsafe : ∀ σ₁, BaseStep.Reducible (e₁, σ₁))
    (hdet : ∀ σ₁ es e₂' σ₂ efs, baseStep (e₁, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    fupd β d E E' iprop(ς i e₁ ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i D -∗ Wit.creds R -∗
        fupd β d E' E (mupd β d E E (glwp β d J g g i E e₂ Φ))))
      ⊢ glwp β d J r g i E e₁ Φ :=
  glwp_lift_pure_det_step_no_fork (ς := ς) E'
    (fun σ₁ => EctxLanguage.primStep_reducible_of_baseStep_reducible (hsafe σ₁))
    (fun σ₁ _ _ _ _ h =>
      hdet _ _ _ _ _ (EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (hsafe σ₁) h))
    hkeep hng

end Lantana

end
