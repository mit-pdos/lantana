/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.OPreds
public import Lantana.BaseLogic.Ranks.Model.MUpd
public import Lantana.BaseLogic.Ranks.Model.OPredsBase

/-! # The ranks of the obligation predicates

In the tower, the parent and thread assertions `parSelf`, `parKids`, `thActive` and `thDone` have
the least rank. -/

@[expose] public noncomputable section

namespace Lantana.Model.OPreds

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

open Ordinals Ordinal

open Fairness.FairnessAssumption (CounterMove GrantsOnly)

open scoped Lantana.Measure

variable {GF : WorldSig}

section Defs

variable [OSatGS_gen GF.G] [OForestGS_gen GF.G]

instance parSelf_hasRank (p : Parent) : HasRank (parSelf (PROP := IProp GF) p) Rank.zero := by
  cases p <;> unfold parSelf <;> infer_instance

instance parKids_hasRank (p : Parent) (K : OblIds) :
    HasRank (parKids (PROP := IProp GF) p K) Rank.zero := by
  unfold parKids; infer_instance

instance thActive_hasRank (i : ThreadId) : HasRank (thActive (PROP := IProp GF) i) Rank.zero := by
  unfold thActive; infer_instance

instance thDone_hasRank (i : ThreadId) : HasRank (thDone (PROP := IProp GF) i) Rank.zero := by
  unfold thDone; infer_instance

end Defs

end Lantana.Model.OPreds
