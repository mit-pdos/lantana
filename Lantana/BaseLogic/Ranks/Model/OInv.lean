/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.OInv
public import Lantana.BaseLogic.Ranks.Model.OSat
public import Lantana.BaseLogic.Ranks.Mask.Invariants

/-! # The ranks of obligation invariants

In the tower, the content `OSat.variant k q P R` has the larger rank of `P` and `R`
(`variant_hasRank`), and the invariant `OSat.oinv` over it the next rank (`oinv_hasRank`). -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI NoStepIndex

variable {GF : WorldSig} [OSatGS_gen GF.G]

namespace OSat

instance variant_hasRank (k : OblId) (q : Qp) (P R : IProp GF) {r₁ r₂ t : GF.I}
    [HasRank P r₁] [HasRank R r₂] [RankEq (Rank.max r₁ r₂) t] :
    HasRank (variant k q P R) t := by
  unfold variant; infer_instance

instance oinv_hasRank [InvGS GF] (N : Namespace) (k : OblId) (q : Qp) (P R : IProp GF)
    {r₁ r₂ r t : GF.I} [HasRank P r₁] [HasRank R r₂] [e : RankEq (Rank.max r₁ r₂) r]
    [RankEq (Rank.succ r) t] : HasRank (oinv N k q P R) t := by
  obtain ⟨rfl⟩ := e
  unfold oinv; infer_instance

end OSat

end Lantana.Model
