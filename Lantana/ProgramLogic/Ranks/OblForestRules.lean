/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForestRules
public import Lantana.ProgramLogic.Ranks.OblForest

/-! # The ranks of the derived obligation predicates

In the tower, the content `Obl.variant k P R` has the larger of the ranks of `P` and `R`, and the
counts of a part of the family (`Fair.countsOn`) and the fuels of an embedded induction
(`embedFuels`) have the least rank. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : WorldSig} {Idx : Type} [ModelGS Idx GF.G]

instance Obl.variant_hasRank (k : OblId) (P R : IProp GF) {r₁ r₂ t : GF.I} [HasRank P r₁]
    [HasRank R r₂] [RankEq (Rank.max r₁ r₂) t] : HasRank (Obl.variant k P R) t := by
  unfold Obl.variant; infer_instance

instance Fair.countsOn_hasRank (S : Idx → Prop) (c : Idx → Nat) :
    HasRank (Fair.countsOn (PROP := IProp GF) S c) Rank.zero := by
  unfold Fair.countsOn; infer_instance

instance embedFuels_hasRank {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (F : OblMap (Layer × Measure)) : HasRank (embedFuels (PROP := IProp GF) hwf a F) Rank.zero := by
  unfold embedFuels; infer_instance

end Lantana
