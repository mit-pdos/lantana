/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.OPredsBase
public import Lantana.BaseLogic.Ranks.Model.OSat
public import Lantana.BaseLogic.Ranks.Model.OWit
public import Lantana.BaseLogic.Ranks.Model.OInv

/-! # The ranks of the predicates on obligations and witnesses

In the tower, the predicates of `OPreds` on obligations and witnesses have the least rank, the
content `oblVariant k P R` the larger rank of `P` and `R`, and the invariant `oblInv` the next
one (`oblInv_hasRank`). -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

open scoped Lantana.Measure

namespace OPreds

variable {GF : WorldSig} [OSatGS_gen GF.G]

instance oblAssigned_hasRank (k : OblId) (q : Qp) :
    HasRank (oblAssigned (PROP := IProp GF) k q) Rank.zero := by
  unfold oblAssigned; infer_instance

instance oblDischarged_hasRank (k : OblId) :
    HasRank (oblDischarged (PROP := IProp GF) k) Rank.zero := by
  unfold oblDischarged; infer_instance

instance oblFuelVal_hasRank (k : OblId) (α : Fuel) :
    HasRank (oblFuelVal (PROP := IProp GF) k α) Rank.zero := by
  unfold oblFuelVal; infer_instance

instance oblFuel_hasRank (k : OblId) (ℓ : Layer) (μ : Measure) :
    HasRank (oblFuel (PROP := IProp GF) k ℓ μ) Rank.zero := by
  unfold oblFuel; infer_instance

instance oblShare_hasRank (k : OblId) : HasRank (oblShare (PROP := IProp GF) k) Rank.zero := by
  unfold oblShare; infer_instance

instance oblVariant_hasRank (k : OblId) (P R : IProp GF) {r₁ r₂ t : GF.I} [HasRank P r₁]
    [HasRank R r₂] [RankEq (Rank.max r₁ r₂) t] :
    HasRank (oblVariant (PROP := IProp GF) k P R) t := by
  unfold oblVariant; infer_instance

instance witBoundVal_hasRank [OWitGS_gen GF.G] (k : OblId) (α : Fuel) :
    HasRank (witBoundVal (PROP := IProp GF) k α) Rank.zero := by
  unfold witBoundVal; infer_instance

instance witCred_hasRank [OWitGS_gen GF.G] (k : OblId) (a : Fuel) :
    HasRank (witCred (PROP := IProp GF) k a) Rank.zero := by
  unfold witCred; infer_instance

instance witLayer_hasRank [OWitGS_gen GF.G] (k : OblId) (ℓ : Layer) :
    HasRank (witLayer (PROP := IProp GF) k ℓ) Rank.zero := by
  unfold witLayer; infer_instance

instance collectFuels_hasRank (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (collectFuels (PROP := IProp GF) α F) Rank.zero := by
  unfold collectFuels; infer_instance

instance witFuels_hasRank [OWitGS_gen GF.G] (k : OblId) (ℓ : Layer) (α : Fuel)
    (F : OblMap (Layer × Measure)) :
    HasRank (witFuels (PROP := IProp GF) k ℓ α F) Rank.zero := by
  unfold witFuels; infer_instance

instance oblInv_hasRank [InvGS GF] (N : Namespace) (k : OblId) (P R : IProp GF)
    {r₁ r₂ r t : GF.I} [HasRank P r₁] [HasRank R r₂] [e : RankEq (Rank.max r₁ r₂) r]
    [RankEq (Rank.succ r) t] : HasRank (oblInv N k P R) t := by
  obtain ⟨rfl⟩ := e
  unfold oblInv; infer_instance

end OPreds

end Lantana.Model
