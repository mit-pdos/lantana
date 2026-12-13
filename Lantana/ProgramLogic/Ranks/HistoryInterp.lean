/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.HistoryInterp
public import Lantana.BaseLogic.Ranks

/-! # The ranks of the history

In the tower, the authoritative history `histAuth` and its snapshots `histEvent`, `histLb` have
the least rank. -/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

variable {Expr State Event : Type} {GF : WorldSig} [HistGS_gen Expr State Event GF.G]

instance histAuth_hasRank (h : List (HistEntry Expr State Event)) :
    HasRank (histAuth (PROP := IProp GF) h) Rank.zero := by
  unfold histAuth; infer_instance

instance histEvent_hasRank (n : Nat) (st : HistEntry Expr State Event) :
    HasRank (histEvent (PROP := IProp GF) n st) Rank.zero := by
  unfold histEvent; infer_instance

instance histLb_hasRank (h : List (HistEntry Expr State Event)) :
    HasRank (histLb (PROP := IProp GF) h) Rank.zero := by
  unfold histLb; infer_instance

end Lantana
