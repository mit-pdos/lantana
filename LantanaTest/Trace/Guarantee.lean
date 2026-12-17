/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace

/-! # Tests of temporal guarantees

Small uses of the rules and of the canonical trace property.
See `Lantana/Trace/Guarantee.lean`. -/

namespace LantanaTest.Trace.Guarantee

open Iris Iris.BI Lantana
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- Pure facts combine. -/
example (φ ψ : Prop) :
    ⊢@{IProp GF} iprop(⌜φ⌝ ∗ ⌜ψ⌝) ⊨ₜ (⌜φ⌝ₜ ∧ₜ ⌜ψ⌝ₜ : TrProp (EventCfg Expr State Event)) := by
  iapply guar_sep Rank.le_rfl Rank.le_rfl $$ [] []
  · iapply guarAt_pure
  · iapply guarAt_pure

/-- An until is fulfilled by its right formula at once. -/
example (G : TrProp (EventCfg Expr State Event)) (φ : Prop) :
    ⊢@{IProp GF} iprop(⌜φ⌝) ⊨ₜ (G Uₜ ⌜φ⌝ₜ) := by
  iapply guarAt_until_now
  iapply guarAt_pure

/-- The canonical trace property is below every guaranteed one. -/
example (Q : IProp GF) {s : GF.I} [HasRank Q s] :
    TrProp.canon (Expr := Expr) (State := State) Q ⊆ ⌜True⌝ₜ :=
  TrProp.canon_le guarAt_true

example (Q : IProp GF) {s : GF.I} [HasRank Q s] :
    TrProp.canon (Expr := Expr) (State := State) Q ⊆ ⌜True⌝ₜ :=
  (guar_canon_complete Q ⌜True⌝ₜ).mp guarAt_true

end LantanaTest.Trace.Guarantee
