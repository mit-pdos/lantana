/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace

/-! # Tests of the run of the trace layer

The guarantee of the shape of the flag, an always of an until or a discharge, with the ranks
found by instance search (the until at `succ zero`, the always at `succ (succ zero)`), once by the
guarantee rules and once by inference at the rank found (`GuarOfAt`).
See `Lantana/Trace/Ranks/TemporalFormulaRun.lean`. -/

namespace LantanaTest.Trace.Ranks.TemporalFormulaRun

open Iris Iris.BI Iris.ProofMode Lantana
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

variable {N N' : Namespace} {k : OblId} {q : Qp} {A B : IProp GF}
  {φ ψ : State → ThreadPool Expr → Prop}

/-- The ranks found for the parts of the Flag shape. -/
example [HasRank A Rank.zero] [HasRank B Rank.zero] :
    HasRank (untilI (Expr := Expr) (State := State) N' k q A B) (Rank.succ Rank.zero) :=
  inferInstance

example [HasRank A Rank.zero] [HasRank B Rank.zero] :
    HasRank (alwaysI (Expr := Expr) (State := State) N
      iprop(untilI (Expr := Expr) (State := State) N' k q A B ∨ (Obl.discharged k ∗ B)))
      (Rank.succ (Rank.succ Rank.zero)) :=
  inferInstance

/-- The Flag shape by the rules: only the rank side conditions are written by hand. -/
example [HasRank A Rank.zero] [StateFact A φ] [HasRank B Rank.zero] [StateFact B ψ] :
    ⊢ alwaysI (Expr := Expr) (State := State) N
        iprop(untilI (Expr := Expr) (State := State) N' k q A B ∨ (Obl.discharged k ∗ B)) ⊨ₜ
      □ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ)) := by
  refine guarAt_alwaysI_valid (Rank.lt_succ _) ?_
  iapply guar_or Rank.le_rfl (Rank.zero_le _) $$ [] []
  · iapply guarAt_untilI_valid (Rank.max_lt (Rank.lt_succ _) (Rank.lt_succ _))
      (guarAt_stateFact A φ) (guarAt_stateFact B ψ)
  · iapply guar_sep (Rank.zero_le _) (Rank.zero_le _) $$ [] []
    · iapply guarAt_true
    · iapply guarAt_stateFact

/-- The Flag shape by inference. -/
example [HasRank A Rank.zero] [StateFact A φ] [HasRank B Rank.zero] [StateFact B ψ] :
    ⊢ alwaysI (Expr := Expr) (State := State) N
        iprop(untilI (Expr := Expr) (State := State) N' k q A B ∨ (Obl.discharged k ∗ B)) ⊨ₜ
      □ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ)) :=
  GuarOfAt.guar_of

end LantanaTest.Trace.Ranks.TemporalFormulaRun
