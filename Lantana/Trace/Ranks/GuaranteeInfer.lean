/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeInfer
public import Lantana.Trace.Ranks.TemporalFormulaRun

/-! # Inferring guarantees: the temporal formulas

The instances of `GuarOfAt` and `IntoGuarAt` for the temporal formulas compare a rank, that of
their content with the level `s` (`RankLe`), which a world decides by evaluation
(`RankLe.offset`, `Lantana.BaseLogic.Ranks.OrdinalRank`); an instance at a rank holds above it
(`GuarOfAt.mono_rank`). -/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Iris.Std LawfulPartialMap
open scoped Lantana.TrProp

universe u

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-- An instance at the rank `r` holds at every rank above `r`: the instance of a definition at the
ranks above its own, from the instance at its own rank found by unfolding it. -/
theorem GuarOfAt.mono_rank {r s : GF.I} {P : IProp GF} {G : TrProp (EventCfg Expr State Event)}
    [hr : RankLe r s] (h : GuarOfAt r P G) : GuarOfAt s P G :=
  ⟨h.guar_of.trans (guarAt_mono_rank hr.le)⟩

theorem IntoGuarAt.mono_rank {r s : GF.I} {P : IProp GF} {G : TrProp (EventCfg Expr State Event)}
    [hr : RankLe r s] (h : IntoGuarAt r P G) : IntoGuarAt s P G :=
  ⟨h.into_guar.trans (guarAt_mono_rank hr.le)⟩

/-! ## Inference -/

section Infer
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s : GF.I}

/-- A leaf that reads a registered entry: the rank `r` of its content is below `s`. -/
instance guarOfAt_alwaysIGuar (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] :
    GuarOfAt s (alwaysIGuar (Expr := Expr) (State := State) N P G) (□ₜ G) :=
  ⟨guarAt_alwaysIGuarAt (Rank.succ_le_iff.mp hr.le)⟩

instance guarOfAt_alwaysIAs (V : IProp GF) [HasRank P r] [HasRank V r']
    [hr : RankLe (Rank.succ r) s] (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r' V G] :
    GuarOfAt s (alwaysIAs (Expr := Expr) (State := State) N P V) (□ₜ G) :=
  ⟨guarAt_alwaysIAs_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of⟩

instance guarOfAt_alwaysI [HasRank P r] [hr : RankLe (Rank.succ r) s]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r P G] :
    GuarOfAt s (alwaysI (Expr := Expr) (State := State) N P) (□ₜ G) :=
  ⟨guarAt_alwaysI_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of⟩

/-- A leaf that reads a registered until: its level `t` is below `s`. -/
instance guarOfAt_untilIGuar (t : GF.I) (G₁ G₂ : TrProp (EventCfg Expr State Event))
    [HasRank P r] [hr : RankLe (Rank.succ t) s] :
    GuarOfAt s (untilIGuar (Expr := Expr) (State := State) t N k q P Q G₁ G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance guarOfAt_untilI [HasRank P r] [HasRank Q r'] [hr : RankLe (Rank.succ (max r r')) s]
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt r P G₁] [GuarOfAt r' Q G₂] :
    GuarOfAt s (untilI (Expr := Expr) (State := State) N k q P Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilI_valid (Rank.succ_le_iff.mp hr.le) GuarOfAt.guar_of GuarOfAt.guar_of⟩

/-- A finally is inferred as such (`finallyI` is not unfolded by instance search). -/
instance guarOfAt_finallyI [HasRank Q r'] [hr : RankLe (Rank.succ r') s]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt r' Q G] :
    GuarOfAt s (finallyI (Expr := Expr) (State := State) N k q Q) (◇ₜ G) :=
  ⟨guarAt_finallyI_valid (Rank.succ_le_iff.mp hr.le) guarAt_true GuarOfAt.guar_of⟩

/-- A done until has no left formula: it is inferred as a finally. -/
instance guarOfAt_untilIDoneGuar (t : GF.I) (G₂ : TrProp (EventCfg Expr State Event))
    [hr : RankLe t s] :
    GuarOfAt s (untilIDoneGuar (Expr := Expr) (State := State) t k Q G₂) (◇ₜ G₂) :=
  ⟨guarAt_untilIDoneGuar hr.le ⌜True⌝ₜ⟩

instance guarOfAt_untilIDone [HasRank Q r'] [hr : RankLe r' s]
    (G₂ : TrProp (EventCfg Expr State Event)) [GuarOfAt r' Q G₂] :
    GuarOfAt s (untilIDone (Expr := Expr) (State := State) k Q) (◇ₜ G₂) :=
  ⟨guarAt_untilIDone_valid hr.le ⌜True⌝ₜ GuarOfAt.guar_of⟩

end Infer

/-! ## Checking against a target -/

section Check
variable {N : Namespace} {k : OblId} {q : Qp} {P Q : IProp GF} {r r' s : GF.I}

/-- The canonical trace property at the rank `r` found for `P`, at every rank above it. -/
instance intoGuarAt_canon [HasRank P r] [hr : RankLe r s] :
    IntoGuarAt s P (TrProp.canon (Expr := Expr) (State := State) P) :=
  ⟨(guarAt_canon r P).trans (guarAt_mono_rank hr.le)⟩

instance intoGuarAt_alwaysIGuar (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] :
    IntoGuarAt s (alwaysIGuar (Expr := Expr) (State := State) N P G) (□ₜ G) :=
  ⟨guarAt_alwaysIGuarAt (Rank.succ_le_iff.mp hr.le)⟩

instance intoGuarAt_alwaysIAs (V : IProp GF) (G : TrProp (EventCfg Expr State Event))
    [HasRank P r] [HasRank V r'] [hr : RankLe (Rank.succ r) s] [IntoGuarAt r' V G] :
    IntoGuarAt s (alwaysIAs (Expr := Expr) (State := State) N P V) (□ₜ G) :=
  ⟨guarAt_alwaysIAs_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar⟩

instance intoGuarAt_alwaysI (G : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [hr : RankLe (Rank.succ r) s] [IntoGuarAt r P G] :
    IntoGuarAt s (alwaysI (Expr := Expr) (State := State) N P) (□ₜ G) :=
  ⟨guarAt_alwaysI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar⟩

instance intoGuarAt_untilIGuar (t : GF.I) (G₁ G₂ : TrProp (EventCfg Expr State Event))
    [HasRank P r] [hr : RankLe (Rank.succ t) s] :
    IntoGuarAt s (untilIGuar (Expr := Expr) (State := State) t N k q P Q G₁ G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIGuar (Rank.succ_le_iff.mp hr.le)⟩

instance intoGuarAt_untilI (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank P r]
    [HasRank Q r'] [hr : RankLe (Rank.succ (max r r')) s] [IntoGuarAt r P G₁]
    [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (untilI (Expr := Expr) (State := State) N k q P Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar IntoGuarAt.into_guar⟩

instance intoGuarAt_finallyI (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [hr : RankLe (Rank.succ r') s] [IntoGuarAt Rank.zero (iprop(True) : IProp GF) G₁]
    [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (finallyI (Expr := Expr) (State := State) N k q Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_finallyI_valid (Rank.succ_le_iff.mp hr.le) IntoGuarAt.into_guar IntoGuarAt.into_guar⟩

/-- A done until, against an until with any left formula. -/
instance intoGuarAt_untilIDoneGuar (t : GF.I) (G₁ G₂ : TrProp (EventCfg Expr State Event))
    [hr : RankLe t s] :
    IntoGuarAt s (untilIDoneGuar (Expr := Expr) (State := State) t k Q G₂) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIDoneGuar hr.le G₁⟩

instance intoGuarAt_untilIDone (G₁ G₂ : TrProp (EventCfg Expr State Event)) [HasRank Q r']
    [hr : RankLe r' s] [IntoGuarAt r' Q G₂] :
    IntoGuarAt s (untilIDone (Expr := Expr) (State := State) k Q) (G₁ Uₜ G₂) :=
  ⟨guarAt_untilIDone_valid hr.le G₁ IntoGuarAt.into_guar⟩

end Check

end Lantana
