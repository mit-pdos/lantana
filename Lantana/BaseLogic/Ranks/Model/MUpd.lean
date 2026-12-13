/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.MUpd
public import Lantana.BaseLogic.Ranks.Model.ModelHistory
public import Lantana.BaseLogic.Ranks.Model.OForest
public import Lantana.BaseLogic.Ranks.Model.OFair
public import Lantana.BaseLogic.Ranks.Mask.FUpd

/-! # The ranks of the model interpretation

In the tower, `modelInterp` has the least rank. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Lantana.Model

open Fairness.FairnessAssumption (CounterMove)

namespace Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

section ModelInterp

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

instance modelInterp_hasRank (h : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    HasRank (modelInterp (PROP := IProp GF) h i Ω W FW n tc crashed) Rank.zero := by
  unfold modelInterp; infer_instance

end ModelInterp

end Model

end Lantana
