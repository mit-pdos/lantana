/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.EctxLifting

/-! # Tests of the lifting lemmas for languages with evaluation contexts

Over an arbitrary `EctxLanguage`: the bind rule at an evaluation context, whose context instance
the language gives, and a pure deterministic base step.
See `Lantana/ProgramLogic/WeakestPre/EctxLifting.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.EctxLifting

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (toVal BaseStep EctxLanguage)
open Iris.ProgramLogic.BaseStep (baseStep)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [EctxLanguage Expr Ectx State Event Val]
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {Φ : Val → iProp B GF}

/-- The bind rule at an evaluation context of the language. -/
example (K : Ectx) {e : Expr} :
    glwp β d J r g i E e (fun v => glwp β d J r g i E (fill K (ofVal v)) Φ) ⊢
      glwp β d J r g i E (fill K e) Φ :=
  glwp_bind K

/-- A pure deterministic base step, paid with one unit of fuel of the bill. -/
example [Inhabited State] (ς : ThreadId → Expr → iProp B GF) [PureExecSI ς i] {e₁ e₂ : Expr}
    (hkeep : KeepsCrashed i e₁) (hng : NeverGranted (Idx := Idx) i e₁)
    (hsafe : ∀ σ₁, BaseStep.Reducible (e₁, σ₁))
    (hdet : ∀ σ₁ es e₂' σ₂ efs, baseStep (e₁, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) (D R : OblIds) :
    ς i e₁ ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ Wit.layers R ∗ glwp β d J g g i E e₂ Φ ⊢
      glwp β d J r g i E e₁ Φ := by
  iintro ⟨Hς, HD, HF, HR, H⟩
  iapply glwp_lift_pure_det_base_step_no_fork (ς := ς) E hkeep hng hsafe hdet
  imodintro
  iframe Hς
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro - - -
  imodintro
  imodintro
  iexact H

end LantanaTest.ProgramLogic.WeakestPre.EctxLifting
