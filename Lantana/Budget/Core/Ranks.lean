/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.Core.Gas
public import Lantana.ProgramLogic.Ranks

/-! # The budget framework in the tower

The ranks of the budget's assertions: units, funds, payments and seeds are fuel of obligations,
ghost state in the base, and gas and clocks are funds, so they all have the least rank. -/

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

instance gas_hasRank (G : OblIds) (L : Layer) (d : Depth) (μ : Measure) :
    HasRank (gas (PROP := IProp GF) G L d μ) Rank.zero := by
  unfold gas; infer_instance

instance clock_hasRank (G : OblIds) (L : Layer) (κ : Cost) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) : HasRank (clock (PROP := IProp GF) G L κ hwf a) Rank.zero := by
  unfold clock; infer_instance

end Lantana.Budget
