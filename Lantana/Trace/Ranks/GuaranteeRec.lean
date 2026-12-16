/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeRec
public import Lantana.Trace.Ranks.GuaranteeInfer

/-! # Guarantees of fixpoints at the rank of the content

A greatest fixpoint guaranteed through the canonical property of the content (`guar_gfp_canon`),
and "infinitely often" as the guarantee of an always over a finally (`guar_always_finally`). The
other rules of `Lantana.Trace.GuaranteeRec` apply to `P ⊨ₜ G` as they stand.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS_gen Idx GF.G]
  [TemporalGS_gen Expr State Event GF.I GF.G] [StateInterp_gen Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-! ## Guarantees of fixpoints -/

section Fixpoints
variable (F : TrProp (EventCfg Expr State Event) → TrProp (EventCfg Expr State Event))
  {P : IProp GF} {s : GF.I} [HasRank P s]

/-- A proposition that guarantees the body at its own canonical property guarantees the
greatest fixpoint. -/
theorem guar_gfp_canon (hP : ⊢ P ⊨ₜ F (TrProp.canon P)) : ⊢ P ⊨ₜ TrProp.gfp F :=
  guarAt_gfp_canon F hP

end Fixpoints

/-! ## Infinitely often -/

/-- An always over a finally guarantees "infinitely often". -/
theorem guar_always_finally (N N' : Namespace) (q : Qp)
    (Q : IProp GF) {r : GF.I} [HasRank Q r] :
    ⊢@{IProp GF} alwaysI (Expr := Expr) (State := State) N
      iprop(∃ k : OblId, finallyI (Expr := Expr) (State := State) N' k q Q) ⊨ₜ
      □ₜ ◇ₜ TrProp.canon Q :=
  guarAt_alwaysI_valid (Rank.lt_succ _)
    ((forall_intro fun _ => guarAt_finallyI_valid (Rank.lt_succ _) guarAt_true (guar_canon Q)).trans
      (guarAt_exists_ghost _))

end Lantana
