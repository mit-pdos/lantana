/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Gas
public import Lantana.Budget.Core.Ranks.Fund

/-! # The ranks of gas and clocks

In the tower, `Budget.gas` and `Budget.clock` are funds: they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.Budget

open Iris NoStepIndex

variable {GF : WorldSig} {Idx : Type} [ModelGS_gen Idx GF.G]

instance gas_hasRank (G : OblIds) (L : Layer) (d : Depth) (μ : Measure) :
    HasRank (gas (PROP := IProp GF) G L d μ) Rank.zero := by
  unfold gas; infer_instance

instance clock_hasRank (G : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) : HasRank (clock (PROP := IProp GF) G L κ hwf a) Rank.zero := by
  unfold clock; infer_instance

end Lantana.Budget
