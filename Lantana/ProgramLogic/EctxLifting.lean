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

public import Lantana.ProgramLogic.PureSteps

/-! # Lifting lemmas for languages with evaluation contexts

The lifting lemmas of `Lantana.ProgramLogic.Lifting` and `Lantana.ProgramLogic.PureSteps` with
base steps and base reducibility, for an Iris-Lean `EctxLanguage`, after Iris-Lean's
`Iris.ProgramLogic.EctxLifting`:
`lwp_lift_base_step`, `lwp_lift_atomic_base_step`, `lwp_lift_pure_det_base_step_no_fork`, and
the bind rule for an evaluation context, `lwp_bind_fill`.
See `docs/program-logic.md`, §3.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic (toVal BaseStep EctxLanguage)
open Iris.ProgramLogic.BaseStep (baseStep)
open Iris.ProgramLogic.EvContext (fill)

section EctxLifting

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : EctxLanguage Expr Ectx State Event Val] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]
  [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]
variable {s : Stuckness} {i : ThreadId} {E E₁ E₂ : CoPset} {e e₁ : Expr} {Φ : Val → PROP}
  {J : lwp.CallSpec_gen Expr Val PROP} {r g : lwp.Hyp_gen Expr Val PROP}

/-- `lwp_bind` at an evaluation context. -/
theorem lwp_bind_fill (K : Ectx) :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v, lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} :=
  lwp_bind (Expr := Expr) K

/-- A step of a base redex that grants nothing, over the state interpretation. -/
theorem lwp_lift_base_step (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜tp[i]? = some (fill K e₁)⌝ → stateInterp σ₁ es tp ={E,∅}=∗
        ⌜BaseStep.Reducible (e₁, σ₁)⌝ ∗
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜baseStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i G -∗ Wit.creds R -∗
            ([∗list] j ∈ List.range efs.length,
              thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗ thCarriers (tp.length + j) ∅) -∗
            (|={∅,E}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
              |={E}=>m (lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }} ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                    {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_lift_step_si he hkeep
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hi Hs with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    cases s
    · exact EctxLanguage.primStep_reducible_of_baseStep_reducible hred
    · trivial
  icases H with ⟨%G, HG, HF, %R, HR, H⟩
  iexists G
  iframe HG HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  iapply H $$ %es' %e₂ %σ₂ %efs
    %(EctxLanguage.baseStep_of_primStep_of_baseStep_reducible hred hstep)

theorem lwp_lift_base_stuck (he : toVal e = none) (hsub : EctxLanguage.SubredexesAreValues e) :
    (∀ (K : Ectx) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜tp[i]? = some (fill K e)⌝ → stateInterp σ es tp ={E,∅}=∗ ⌜BaseStep.Stuck (e, σ)⌝)
      ⊢ lWP[J]⟨r, g⟩ e @ i; E ?{{ Φ }} := by
  iintro H
  iapply lwp_lift_stuck he
  iintro %K %σ %es %tp %hK %hi Hs
  imod H $$ %K %σ %es %tp %hi Hs with %hstuck
  imodintro
  ipureintro
  exact EctxLanguage.primStep_stuck_of_baseStep_stuck hstuck hsub

theorem lwp_lift_pure_base_stuck (he : toVal e = none) (hsub : EctxLanguage.SubredexesAreValues e)
    (hstuck : ∀ σ, BaseStep.Stuck (e, σ)) : iprop(True) ⊢ lWP[J]⟨r, g⟩ e @ i; E ?{{ Φ }} := by
  iintro -
  iapply lwp_lift_base_stuck he hsub
  iintro %K %σ %es %tp %hi -
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro -
  ipureintro
  exact hstuck σ

/-- An atomic step of a base redex that grants nothing: the thread reaches a value. -/
theorem lwp_lift_atomic_base_step (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜tp[i]? = some (fill K e₁)⌝ → stateInterp σ₁ es tp ={E₁,E₂}=∗
        ⌜BaseStep.Reducible (e₁, σ₁)⌝ ∗
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜baseStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i G -∗ Wit.creds R -∗
            ([∗list] j ∈ List.range efs.length,
              thActive (tp.length + j) ∗ thKids (tp.length + j) ∅ ∗ thCarriers (tp.length + j) ∅) -∗
            (|={E₂,E₁}=> stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂) ++ efs) ∗
              |={E₁}=>m ((∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
                [∗list] j ↦ ef ∈ efs,
                  lWP[J]⟨g, g⟩ ef @ s; (tp.length + j); ⊤
                    {{ lwp.liftTerm (tp.length + j) L.forkPost }}))))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E₁ {{ Φ }} := by
  iintro H
  iapply lwp_lift_atomic_step he hkeep
  iintro %K %σ₁ %es %tp %hK %hi Hs
  imod H $$ %K %σ₁ %es %tp %hi Hs with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    cases s
    · exact EctxLanguage.primStep_reducible_of_baseStep_reducible hred
    · trivial
  icases H with ⟨%G, HG, HF, %R, HR, H⟩
  iexists G
  iframe HG HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  iapply H $$ %es' %e₂ %σ₂ %efs
    %(EctxLanguage.baseStep_of_primStep_of_baseStep_reducible hred hstep)

/-- An atomic step of a base redex that forks no thread and grants nothing. -/
theorem lwp_lift_atomic_base_step_no_fork (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁) :
    (∀ (K : Ectx) (σ₁ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜tp[i]? = some (fill K e₁)⌝ → stateInterp σ₁ es tp ={E₁,E₂}=∗
        ⌜BaseStep.Reducible (e₁, σ₁)⌝ ∗
        ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
          ∀ (es' : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
            ⌜baseStep (e₁, σ₁) es' (e₂, σ₂, efs)⌝ ={∅}=∗
            ⌜Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁)
              (tp.set i (fill K e₂) ++ efs, σ₂)⌝ ∗
            (thCarriers i G -∗ Wit.creds R -∗
            (|={E₂,E₁}=> ⌜efs = []⌝ ∗ stateInterp σ₂ (es ++ es') (tp.set i (fill K e₂)) ∗
              ∃ v, ⌜toVal e₂ = some v⌝ ∗ |={E₁}=>m Φ v)))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E₁ {{ Φ }} := by
  iintro H
  iapply lwp_lift_atomic_base_step he hkeep
  iintro %K %σ₁ %es %tp %hi Hs
  imod H $$ %K %σ₁ %es %tp %hi Hs with ⟨%hred, %G, HG, HF, %R, HR, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists G
  iframe HG HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hstep
  imod H $$ %es' %e₂ %σ₂ %efs %hstep with ⟨%hu, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hu
  iintro HG HW -
  ispecialize H $$ HG HW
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
theorem lwp_lift_pure_det_base_step_no_fork [Inhabited State] {ς : ThreadId → Expr → PROP}
    [PureExecSI ς i] (E' : CoPset) {e₂ : Expr} (he : toVal e₁ = none) (hkeep : KeepsCrashed i e₁)
    (hng : NeverGranted (Idx := Idx) i e₁) (hsafe : ∀ σ₁, BaseStep.Reducible (e₁, σ₁))
    (hdet : ∀ σ₁ es e₂' σ₂ efs, baseStep (e₁, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) :
    (|={E,E'}=> ς i e₁ ∗ ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i G -∗ Wit.creds R -∗
        (|={E',E}=> |={E}=>m lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }})))
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} :=
  lwp_lift_pure_det_step_no_fork (ς := ς) E'
    (fun σ₁ => by
      cases s
      · exact EctxLanguage.primStep_reducible_of_baseStep_reducible (hsafe σ₁)
      · exact he)
    (fun σ₁ _ _ _ _ h =>
      hdet _ _ _ _ _ (EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (hsafe σ₁) h))
    hkeep hng

end EctxLifting

end Lantana
