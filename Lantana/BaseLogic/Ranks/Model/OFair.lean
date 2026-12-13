/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.OFair
public import Lantana.BaseLogic.Ranks.Model.OPredsBase

/-! # The ranks of fair witnesses

In the tower, the assertions of `OFair` and the interpretation `ofair` have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

open Fairness.FairnessAssumption (CounterMove GrantsOnly)

open scoped Lantana.Measure

attribute [local instance] OFairGpreS_gen.witG OFairGpreS_gen.recordG OFairGpreS_gen.countsG
  OFairGS_gen.witGS

namespace OFair

variable {Idx : Type} {GF : WorldSig} [OFairGS_gen Idx GF.G]

instance granted_hasRank (f : Idx) (e : Nat) :
    HasRank (granted (PROP := IProp GF) f e) Rank.zero := by
  unfold granted; infer_instance

instance counts_hasRank (c : FunMap Idx Nat) : HasRank (counts (PROP := IProp GF) c) Rank.zero := by
  unfold counts; infer_instance

instance count_hasRank (f : Idx) (e : Nat) : HasRank (count (PROP := IProp GF) f e) Rank.zero := by
  unfold count; infer_instance

instance bound_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (bound (PROP := IProp GF) k a) Rank.zero := by
  unfold bound; infer_instance

instance wit_hasRank (k : FairWitId) (f : Idx) (e : Nat) :
    HasRank (wit (PROP := IProp GF) k f e) Rank.zero := by
  unfold wit; infer_instance

instance cred_hasRank (k : FairWitId) (a : Fuel) :
    HasRank (cred (PROP := IProp GF) k a) Rank.zero := by
  unfold cred; infer_instance

instance countsAuth_hasRank (E : Idx → Nat) :
    HasRank (countsAuth (PROP := IProp GF) E) Rank.zero := by
  unfold countsAuth; infer_instance

instance recordAuth_hasRank (Rs : FairWitMap (Idx × Nat)) :
    HasRank (recordAuth (PROP := IProp GF) Rs) Rank.zero := by
  unfold recordAuth; infer_instance

instance witInv_hasRank (E : Idx → Nat) (k : FairWitId) (f : Idx) (w : FairWitness) :
    HasRank (witInv (PROP := IProp GF) E k f w) Rank.zero := by
  cases w <;> infer_instance

instance outcome_hasRank (k : FairWitId) (f : Idx) (e : Nat) (m : CounterMove) :
    HasRank (outcome (PROP := IProp GF) k f e m) Rank.zero := by
  cases m <;> infer_instance

end OFair

section Ofair

variable {Idx : Type} {GF : WorldSig} [OFairGS_gen Idx GF.G]

instance ofair_hasRank (FW : FairWitMap (Idx × FairWitness)) :
    HasRank (ofair (PROP := IProp GF) FW) Rank.zero := by
  unfold ofair; infer_instance

end Ofair

namespace OFair

variable {Idx : Type} {GF : WorldSig} [OSatGS_gen GF.G] [OFairGS_gen Idx GF.G]

instance fuels_hasRank (k : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) :
    HasRank (fuels (PROP := IProp GF) k α F) Rank.zero := by
  unfold fuels; infer_instance

end OFair

end Lantana.Model
