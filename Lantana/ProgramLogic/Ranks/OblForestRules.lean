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
(`embedFuels`) have the least rank. The propositions of the tower are discrete, so the model
update is a homomorphism of separating conjunctions (`mupd_sep_homomorphism`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

instance Obl.variant_hasRank (k : OblId) (P R : IProp GF) {r₁ r₂ t : GF.I} [HasRank P r₁]
    [HasRank R r₂] [RankEq (Rank.max r₁ r₂) t] : HasRank (Obl.variant k P R) t := by
  unfold Obl.variant; infer_instance

instance Fair.countsOn_hasRank (S : Idx → Prop) (c : Idx → Nat) :
    HasRank (Fair.countsOn (PROP := IProp GF) S c) Rank.zero := by
  unfold Fair.countsOn; infer_instance

instance embedFuels_hasRank {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (F : OblMap (Layer × Measure)) : HasRank (embedFuels (PROP := IProp GF) hwf a F) Rank.zero := by
  unfold embedFuels; infer_instance

/-- The model update at a mask maps `∗` and `emp` of the tower into themselves. -/
instance mupd_sep_homomorphism {Expr State Event : Type} [InvGS GF]
    [TemporalGS_gen Expr State Event GF.I GF.G] [StateInterp_gen Expr State Event (IProp GF)]
    [TemporalInterp_gen Expr State Event (IProp GF)] (E : CoPset) :
    Algebra.MonoidHomomorphism (M₁ := IProp GF) BIBase.sep BIBase.sep BIBase.emp BIBase.emp
      (flip Entails) (mupd (Expr := Expr) (State := State) E E) where
  rel_refl := .rfl
  rel_trans := flip .trans
  op_proper := sep_mono
  map_ne := ⟨by rintro _ _ _ h; exact (h : _ = _) ▸ rfl⟩
  map_op := mupd_sep
  map_unit := mupd_intro

end Lantana
