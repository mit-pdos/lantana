/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Fund
public import Lantana.ProgramLogic.Ranks

/-! # The ranks of units and funds

In the tower, `Budget.fund`, `Budget.unit`, `Budget.paid` and `Budget.seed` are fuel of
obligations, ghost state in the base: they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Iris NoStepIndex

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

instance fund_hasRank (G : OblIds) (L : Layer) (μ : Measure) :
    HasRank (fund (PROP := IProp GF) G L μ) Rank.zero := by
  unfold fund; infer_instance

instance unit_hasRank (G : OblIds) (L : Layer) (d : Depth) :
    HasRank (unit (PROP := IProp GF) G L d) Rank.zero := by
  unfold unit; infer_instance

instance paid_hasRank (G : OblIds) (L : Layer) (κ : Cost) :
    HasRank (paid (PROP := IProp GF) G L κ) Rank.zero := by
  unfold paid; infer_instance

instance seed_hasRank (G : OblIds) (ℓ : Layer) :
    HasRank (seed (PROP := IProp GF) G ℓ) Rank.zero := by
  unfold seed; infer_instance

end Lantana.Budget
