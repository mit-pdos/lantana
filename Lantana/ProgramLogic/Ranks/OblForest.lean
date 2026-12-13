/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.OblForest
public import Lantana.ProgramLogic.Ranks.TemporalRegistry

/-! # The ranks of the obligation-forest interface

In the tower, the predicates of the interface (`Par.kids`, `Th.*`, `Obl.assigned`,
`Obl.discharged`, `Obl.fuel`, `Wit.*`, `Fair.*`) have the least rank, and the invariant
`Obl.inv N k P R` has the rank above the larger of the ranks of `P` and `R`
(`Obl.inv_hasRank`); stored under any label, it fits at the rank above the label's
(`Obl.fits_inv`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Fairness.FairnessAssumption (CounterMove)
open scoped Lantana.Measure

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

instance Par.kids_hasRank (p : Parent) (K : OblIds) :
    HasRank (Par.kids (PROP := IProp GF) p K) Rank.zero := by
  unfold Par.kids; infer_instance

instance Th.active_hasRank (i : ThreadId) : HasRank (Th.active (PROP := IProp GF) i) Rank.zero := by
  unfold Th.active; infer_instance

instance Th.carriers_hasRank (i : ThreadId) (B : OblIds) :
    HasRank (Th.carriers (PROP := IProp GF) i B) Rank.zero := by
  unfold Th.carriers; infer_instance

instance Par.bill_hasRank (p : Parent) (B : OblIds) :
    HasRank (Par.bill (PROP := IProp GF) p B) Rank.zero := by
  cases p <;> infer_instance

instance Th.done_hasRank (i : ThreadId) : HasRank (Th.done (PROP := IProp GF) i) Rank.zero := by
  unfold Th.done; infer_instance

instance Obl.assigned_hasRank (k : OblId) (q : Qp) :
    HasRank (Obl.assigned (PROP := IProp GF) k q) Rank.zero := by
  unfold Obl.assigned; infer_instance

instance Obl.discharged_hasRank (k : OblId) :
    HasRank (Obl.discharged (PROP := IProp GF) k) Rank.zero := by
  unfold Obl.discharged; infer_instance

instance Obl.fuel_hasRank (k : OblId) (ℓ : Layer) (μ : Measure) :
    HasRank (Obl.fuel (PROP := IProp GF) k ℓ μ) Rank.zero := by
  unfold Obl.fuel; infer_instance

instance Obl.inv_hasRank [InvGS GF] (N : Namespace) (k : OblId) (P R : IProp GF)
    {r₁ r₂ r t : GF.I} [HasRank P r₁] [HasRank R r₂] [e : RankEq (Rank.max r₁ r₂) r]
    [RankEq (Rank.succ r) t] : HasRank (Obl.inv N k P R) t := by
  obtain ⟨rfl⟩ := e
  unfold Obl.inv; infer_instance

/-- The invariant of an obligation whose content is stored under a label of rank `r` fits at
`Rank.succ r`. -/
theorem Obl.fits_inv [InvGS GF] (N : Namespace) (k : OblId) (P R : IProp GF)
    {c : Label GF.I (GRes GF.G) GF.F GF.U} [Stored (Obl.content k P R) c] :
    Fits (Rank.succ c.1) (Obl.inv N k P R) := by
  unfold Obl.inv Model.OPreds.oblInv Model.OSat.oinv Mask.inv
  exact Fits.sep (HasRank.fits_of_le (Rank.zero_le _)) (fits_invL N c)

instance Wit.layer_hasRank (k : OblId) (ℓ : Layer) :
    HasRank (Wit.layer (PROP := IProp GF) k ℓ) Rank.zero := by
  unfold Wit.layer; infer_instance

instance Wit.cred_hasRank (k : OblId) (a : Fuel) :
    HasRank (Wit.cred (PROP := IProp GF) k a) Rank.zero := by
  unfold Wit.cred; infer_instance

instance Wit.fuels_hasRank (k : OblId) (ℓ : Layer) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (Wit.fuels (PROP := IProp GF) k ℓ α F) Rank.zero := by
  unfold Wit.fuels; infer_instance

instance Fair.counts_hasRank (c : FunMap Idx Nat) :
    HasRank (Fair.counts (PROP := IProp GF) c) Rank.zero := by
  unfold Fair.counts; infer_instance

instance Fair.count_hasRank (f : Idx) (e : Nat) :
    HasRank (Fair.count (PROP := IProp GF) f e) Rank.zero := by
  unfold Fair.count; infer_instance

instance Fair.granted_hasRank (f : Idx) (e : Nat) :
    HasRank (Fair.granted (PROP := IProp GF) f e) Rank.zero := by
  unfold Fair.granted; infer_instance

instance Fair.wit_hasRank (k : FairWitId) (f : Idx) (e : Nat) :
    HasRank (Fair.wit (PROP := IProp GF) k f e) Rank.zero := by
  unfold Fair.wit; infer_instance

instance Fair.cred_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (Fair.cred (PROP := IProp GF) k a) Rank.zero := by
  unfold Fair.cred; infer_instance

instance Fair.fuels_hasRank (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (Fair.fuels (PROP := IProp GF) k α F) Rank.zero := by
  unfold Fair.fuels; infer_instance

instance Fair.outcome_hasRank (k : FairWitId) (f : Idx) (e : Nat) (m : CounterMove) :
    HasRank (Fair.outcome (PROP := IProp GF) k f e m) Rank.zero := by
  cases m <;> infer_instance

instance Par.below_hasRank (p : Parent) (ℓ : Layer) :
    HasRank (Par.below (PROP := IProp GF) p ℓ) Rank.zero := by
  cases p <;> (unfold Par.below; infer_instance)

instance Par.le_hasRank (p : Parent) (ℓ : Layer) :
    HasRank (Par.le (PROP := IProp GF) p ℓ) Rank.zero := by
  cases p <;> (unfold Par.le; infer_instance)

instance Obl.fuels_hasRank (K : OblIds) (n : Measure) :
    HasRank (Obl.fuels (PROP := IProp GF) K n) Rank.zero := by
  unfold Obl.fuels; infer_instance

instance Wit.layers_hasRank (R : OblIds) : HasRank (Wit.layers (PROP := IProp GF) R) Rank.zero := by
  unfold Wit.layers; infer_instance

instance Wit.creds_hasRank (R : OblIds) : HasRank (Wit.creds (PROP := IProp GF) R) Rank.zero := by
  unfold Wit.creds; infer_instance

instance Fair.witnesses_hasRank (Rf : FairWitIds) :
    HasRank (Fair.witnesses (PROP := IProp GF) Rf) Rank.zero := by
  unfold Fair.witnesses; infer_instance

instance Fair.outcomes_hasRank (mv : Idx → CounterMove) (Rf : FairWitIds) :
    HasRank (Fair.outcomes (PROP := IProp GF) mv Rf) Rank.zero := by
  unfold Fair.outcomes; infer_instance

end Lantana
