/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.OForest
public import Lantana.BaseLogic.Ranks.Model.OSat

/-! # The ranks of the obligation forest

In the tower, the assertions of `OForest` and the interpretation `oforest` have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

namespace OForest

variable {GF : WorldSig} [OForestGS_gen GF.G]

instance kids_hasRank (p : Parent) (K : OblIds) :
    HasRank (kids (PROP := IProp GF) p K) Rank.zero := by
  unfold kids; infer_instance

instance kidsAuth_hasRank (M : ParentMap OblIds) :
    HasRank (kidsAuth (PROP := IProp GF) M) Rank.zero := by
  unfold kidsAuth; infer_instance

instance exec_hasRank (i : ThreadId) (q : Qp) :
    HasRank (exec (PROP := IProp GF) i q) Rank.zero := by
  unfold exec; infer_instance

instance done_hasRank (i : ThreadId) : HasRank (done (PROP := IProp GF) i) Rank.zero := by
  unfold done; infer_instance

instance statusAuth_hasRank (T : ThreadMap ThreadStatus) :
    HasRank (statusAuth (PROP := IProp GF) T) Rank.zero := by
  unfold statusAuth; infer_instance

instance bill_hasRank (i : ThreadId) (B : OblIds) :
    HasRank (bill (PROP := IProp GF) i B) Rank.zero := by
  unfold bill; infer_instance

instance billAuth_hasRank (C : ThreadMap OblIds) :
    HasRank (billAuth (PROP := IProp GF) C) Rank.zero := by
  unfold billAuth; infer_instance

instance parBill_hasRank (p : Parent) (B : OblIds) :
    HasRank (parBill (PROP := IProp GF) p B) Rank.zero := by
  cases p <;> unfold parBill <;> infer_instance

end OForest

namespace OForest

variable {GF : WorldSig} [OForestGS_gen GF.G]

instance threadInv_hasRank (Ω : Obligations) (Par : OblMap Parent) (i : ThreadId) :
    HasRank (threadInv (PROP := IProp GF) Ω Par i) Rank.zero := by
  unfold threadInv; infer_instance

instance node_hasRank (i : ThreadId) : HasRank (node (PROP := IProp GF) i) Rank.zero := by
  unfold node; infer_instance

instance crashedInv_hasRank (crashed : ThreadId → Prop) (i : ThreadId) :
    HasRank (crashedInv (PROP := IProp GF) crashed i) Rank.zero := by
  unfold crashedInv; infer_instance

end OForest

section Nodes

variable {GF : WorldSig} [OSatGS_gen GF.G]

instance OForest.oblPiece_hasRank (Ω : Obligations) (x : OblId) (p : Parent) :
    HasRank (OForest.oblPiece (PROP := IProp GF) Ω x p) Rank.zero := by
  cases p <;> unfold OForest.oblPiece <;> infer_instance

instance OForest.oblNode_hasRank (Ω : Obligations) (x : OblId) (p : Parent) :
    HasRank (OForest.oblNode (PROP := IProp GF) Ω x p) Rank.zero := by
  unfold OForest.oblNode; infer_instance

instance OForest.oblPieceStepped_hasRank (Ω : Obligations) (i : ThreadId) (x : OblId)
    (p : Parent) :
    HasRank (OForest.oblPieceStepped (PROP := IProp GF) Ω i x p) Rank.zero := by
  cases p <;> unfold OForest.oblPieceStepped <;> infer_instance

instance OForest.oblNodeStepped_hasRank (Ω : Obligations) (i : ThreadId) (x : OblId) (p : Parent) :
    HasRank (OForest.oblNodeStepped (PROP := IProp GF) Ω i x p) Rank.zero := by
  unfold OForest.oblNodeStepped; infer_instance

end Nodes

section Oforest

variable {GF : WorldSig} [OSatGS_gen GF.G] [OForestGS_gen GF.G] {crashed : ThreadId → Prop}

instance oforest_hasRank (Ω : Obligations) (tc : Nat) (crashed : ThreadId → Prop) :
    HasRank (oforest (PROP := IProp GF) Ω tc crashed) Rank.zero := by
  unfold oforest; infer_instance

end Oforest

end Lantana.Model
