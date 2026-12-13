/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.OSat
public import Lantana.BaseLogic.Ranks.Ghost.Lib.GhostMap
public import Lantana.BaseLogic.Ranks.IProp

/-! # The ranks of the obligation state

In the tower, the assertions of `OSat` and the interpretation `osat` own ghost state in the base:
they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

namespace OSat

variable {GF : WorldSig} [OSatGS_gen GF.G]

instance boundOwn_hasRank (γ : GName) (β : Fuel) :
    HasRank (boundOwn (PROP := IProp GF) γ β) Rank.zero := by
  unfold boundOwn; infer_instance

instance bankOwn_hasRank (γ : GName) (x : Bank Fuel) :
    HasRank (bankOwn (PROP := IProp GF) γ x) Rank.zero := by
  unfold bankOwn; infer_instance

instance names_hasRank (k : OblId) (ns : OblNames) :
    HasRank (names (PROP := IProp GF) k ns) Rank.zero := by
  unfold names; infer_instance

instance elem_hasRank (k : OblId) : HasRank (elem (PROP := IProp GF) k) Rank.zero := by
  unfold elem; infer_instance

instance bound_hasRank (k : OblId) (β : Fuel) :
    HasRank (bound (PROP := IProp GF) k β) Rank.zero := by
  unfold bound; infer_instance

instance assigned_hasRank (k : OblId) (q : Qp) :
    HasRank (assigned (PROP := IProp GF) k q) Rank.zero := by
  unfold assigned; infer_instance

instance discharged_hasRank (k : OblId) : HasRank (discharged (PROP := IProp GF) k) Rank.zero := by
  unfold discharged; infer_instance

instance fuel_hasRank (k : OblId) (a : Fuel) : HasRank (fuel (PROP := IProp GF) k a) Rank.zero := by
  unfold fuel; infer_instance

instance supply_hasRank (k : OblId) (a : Fuel) (q : Qp) :
    HasRank (supply (PROP := IProp GF) k a q) Rank.zero := by
  unfold supply; infer_instance

instance stateAuth_hasRank (S : OblMap Bool) :
    HasRank (stateAuth (PROP := IProp GF) S) Rank.zero := by
  unfold stateAuth; infer_instance

instance namesAuth_hasRank (Ns : OblMap OblNames) :
    HasRank (namesAuth (PROP := IProp GF) Ns) Rank.zero := by
  unfold namesAuth; infer_instance

instance oblInv_hasRank (k : OblId) (g : Obligation) :
    HasRank (oblInv (PROP := IProp GF) k g) Rank.zero := by
  cases g <;> unfold oblInv <;> infer_instance

end OSat

section Osat

variable {GF : WorldSig} [OSatGS_gen GF.G]

instance osat_hasRank (Ω : Obligations) : HasRank (osat (PROP := IProp GF) Ω) Rank.zero := by
  unfold osat; infer_instance

end Osat

end Lantana.Model
