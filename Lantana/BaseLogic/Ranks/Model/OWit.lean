/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.OWit
public import Lantana.BaseLogic.Ranks.Model.OSat

/-! # The ranks of the witness layer

In the tower, the assertions of `OWit` and the interpretation `owit` have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

namespace OWit

variable {GF : WorldSig} [OWitGS_gen GF.G]

instance names_hasRank (k : OblId) (γ : GName) :
    HasRank (names (PROP := IProp GF) k γ) Rank.zero := by
  unfold names; infer_instance

instance namesAuth_hasRank (Ns : OblMap GName) :
    HasRank (namesAuth (PROP := IProp GF) Ns) Rank.zero := by
  unfold namesAuth; infer_instance

instance credOwn_hasRank (γ : GName) (x : BCred Fuel) :
    HasRank (credOwn (PROP := IProp GF) γ x) Rank.zero := by
  unfold credOwn; infer_instance

instance bound_hasRank (k : OblId) (ℵ : Fuel) :
    HasRank (bound (PROP := IProp GF) k ℵ) Rank.zero := by
  unfold bound; infer_instance

instance cred_hasRank (k : OblId) (a : Fuel) : HasRank (cred (PROP := IProp GF) k a) Rank.zero := by
  unfold cred; infer_instance

instance witInv_hasRank [OSatGS_gen GF.G] (k : OblId) (w : Witness) :
    HasRank (witInv (PROP := IProp GF) k w) Rank.zero := by
  cases w <;> infer_instance

end OWit

section Owit

variable {GF : WorldSig} [OSatGS_gen GF.G] [OWitGS_gen GF.G]

instance owit_hasRank (W : Witnesses) : HasRank (owit (PROP := IProp GF) W) Rank.zero := by
  unfold owit; infer_instance

end Owit

end Lantana.Model
