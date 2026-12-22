/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Extensions.GuaranteeRec

/-! # Tests of the guarantees of fixed points

Under any bound at any decoder, over any language: a greatest fixed point by coinduction and
through the canonical property, a least fixed point by a ranking and by one unfolding, and the
renewed eventuality read as an eventuality. See `Lantana/Extensions/GuaranteeRec.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Extensions.GuaranteeRec

open Iris Iris.BI NoStepIndex Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type}
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF} {s : Ordinal.{0}}
  {P : iProp B GF} {T : TrProp (EventCfg Expr State Event)}

/-- The body of a least fixed point that adds `T` as a way out. -/
abbrev orBody (T X : TrProp (EventCfg Expr State Event)) : TrProp (EventCfg Expr State Event) :=
  T ∨ₜ X

/-- The body is monotone. -/
theorem orBody_mono : TrProp.Mono (orBody T) :=
  fun _ _ h τ hX => hX.imp id (h τ)

/-- A greatest fixed point by coinduction: `T` is a post-fixed point of `X ∧ T`. -/
example : guarAt β d s P T ⊢ guarAt β d s P (TrProp.gfp fun X => X ∧ₜ T) :=
  guarAt_gfp_coind _ fun _ h => ⟨h, h⟩

/-- A greatest fixed point through the canonical property of the proposition. -/
example : ⊢ guarAt β d s P (TrProp.gfp fun X => X ∨ₜ T) :=
  guarAt_gfp_canon _ ((guarAt_canon s P).trans (guarAt_weaken fun _ h => Or.inl h))

/-- A least fixed point by a ranking that is constant in the fuel, at any fuel. -/
example (α : Fuel) : guarAt β d s P T ⊢ guarAt β d s P (TrProp.lfp (orBody T)) :=
  guarAt_lfp_rank _ orBody_mono (fun _ => T) (fun _ _ h => Or.inl h) α

/-- A least fixed point by one unfolding. -/
example : guarAt β d s P T ⊢ guarAt β d s P (TrProp.lfp (orBody T)) :=
  (guarAt_weaken (H := orBody T (TrProp.lfp (orBody T))) fun _ h => Or.inl h).trans
    (guarAt_lfp_fold _ orBody_mono)

/-- The renewed eventuality and the eventuality, both ways. -/
example : guarAt β d s P (◇ₜ T) ⊣⊢ guarAt β d s P (TrProp.gfp (TrProp.renewBody T)) :=
  ⟨guarAt_weaken (TrProp.eventually_subset_gfp_renewBody T),
    guarAt_weaken (TrProp.gfp_renewBody_subset T)⟩

end LantanaTest.Extensions.GuaranteeRec

end
