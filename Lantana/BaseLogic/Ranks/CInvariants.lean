/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.CInvariants
public import Lantana.BaseLogic.Ranks.Mask.Invariants

/-! # The ranks of cancelable invariants

In the tower, a token `CancelableInvariant.own γ p` has the least rank (`instHasRankOwn`), and the
cancelable invariant of a body of rank `r` the next rank (`instHasRankCinv`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI NoStepIndex

universe u

namespace CancelableInvariant

variable {GF : WorldSig.{u}} [W : CInvG_gen GF.G]

instance instHasRankOwn (γ : GName) (p : Qp) :
    HasRank (own (PROP := IProp GF) γ p) Rank.zero := by
  unfold own; infer_instance

instance instHasRankCinv [InvGS GF] (N : Namespace) (γ : GName) (P : IProp GF) {r t : GF.I}
    [HasRank P r] [RankEq (Rank.succ r) t] : HasRank (cinv N γ P) t := by
  unfold cinv; infer_instance

end CancelableInvariant

end Lantana
