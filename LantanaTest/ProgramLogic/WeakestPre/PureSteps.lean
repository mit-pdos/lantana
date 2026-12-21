/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.PureSteps

/-! # Tests of the pure steps

The pure-step lifting lemmas over an arbitrary language: one deterministic step for any family
of configurations, and two steps paid at once.
See `Lantana/ProgramLogic/WeakestPre/PureSteps.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.PureSteps

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.PrimStep (primStep Reducible)
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {Φ : Val → iProp B GF}

/-! ## One deterministic step, for any family of configurations -/

/-- The masks stay at `E`, the fuel of one step is paid, and the reduct continues in `W`. -/
example [Inhabited State] (W : LConf B GF Expr Val → iProp B GF)
    (ς : ThreadId → Expr → iProp B GF) [PureExecSI ς i] {e₁ e₂ : Expr}
    (hsafe : ∀ σ₁, Reducible (e₁, σ₁))
    (hdet : ∀ σ₁ es e₂' σ₂ efs, primStep (e₁, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = []) (hkeep : KeepsCrashed i e₁)
    (hng : NeverGranted (Idx := Idx) i e₁) (D R : OblIds) :
    ς i e₁ ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ Wit.layers R ∗ W (i, E, e₂, Φ) ⊢
      lwpPre β d W (i, E, e₁, Φ) := by
  iintro ⟨Hς, HD, HF, HR, HW⟩
  iapply lwpPre_lift_pure_det_step_no_fork (ς := ς) E hsafe hdet hkeep hng
  imodintro
  iframe Hς
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro - - -
  imodintro
  imodintro
  iexact HW

/-! ## Two pure steps paid at once, each keeping the crashed threads and granting nothing -/

example [Inhabited State] (ς : ThreadId → Expr → iProp B GF) [PureExecSI ς i] {e₁ e₂ : Expr}
    [Language.PureExec True 2 e₁ e₂] (D R : OblIds)
    (hkeep : ∀ e e' : Expr, Language.PurePrimStep e e' → KeepsCrashed i e)
    (hng : ∀ e e' : Expr, Language.PurePrimStep e e' → NeverGranted (Idx := Idx) i e) :
    ς i e₁ ∗ thCarriers i D ∗ Obl.fuels D ((2 : Nat) : Measure) ∗ Wit.layers R ∗
      (ς i e₂ -∗ thCarriers i D -∗
        ([∗set] r ∈ R, Wit.cred r ((2 : Nat) : Fuel) ∨ Obl.discharged r) -∗
        mupd β d E E (glwp β d J g g i E e₂ Φ))
      ⊢ glwp β d J r g i E e₁ Φ :=
  glwp_pure_step_simple 2 (by omega) D R trivial hkeep hng

end LantanaTest.ProgramLogic.WeakestPre.PureSteps
