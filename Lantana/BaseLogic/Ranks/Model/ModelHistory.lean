/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.ModelHistory
public import Lantana.BaseLogic.Ranks.Ghost.Lib.MonoList
public import Lantana.BaseLogic.Ranks.IProp

/-! # The ranks of the model history

In the tower, the history assertions `MHist.auth`, `MHist.event`, `modelHistoryInterp` and
`eventObl` have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

namespace MHist

variable {GF : WorldSig} [MHistGS_gen GF.G]

open MonoList

instance auth_hasRank (h : List MEvent) : HasRank (auth (PROP := IProp GF) h) Rank.zero := by
  unfold auth; infer_instance

instance event_hasRank (i : Nat) (e : MEvent) :
    HasRank (event (PROP := IProp GF) i e) Rank.zero := by
  unfold event; infer_instance

end MHist

section Interp

variable {GF : WorldSig} [MHistGS_gen GF.G]

instance modelHistoryInterp_hasRank (h : List MEvent) (i n : Nat) (Ω : Obligations) :
    HasRank (modelHistoryInterp (PROP := IProp GF) h i n Ω) Rank.zero := by
  unfold modelHistoryInterp; infer_instance

instance eventObl_hasRank (i : Nat) (e : MEvent) (k : OblId) (o : Obligation) :
    HasRank (eventObl (PROP := IProp GF) i e k o) Rank.zero := by
  unfold eventObl; infer_instance

end Interp

end Lantana.Model
