/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.LockLevel
public import Lantana.BaseLogic.Ranks.IProp

/-! # The ranks of lock levels

In the tower, `lockLevel` and `lockLevelLb` own ghost state in the base: they have the least rank.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Lantana.AuthMra NoStepIndex

section LockLevel

variable {GF : WorldSig} [LockLevelG_gen GF.G]

/-- The authority has the least rank. -/
instance HasRank.lockLevel (γ : GName) (dq : DFrac) (ℓ : Layer) :
    HasRank (Lantana.lockLevel (PROP := IProp GF) γ dq ℓ) Rank.zero := by
  unfold Lantana.lockLevel; infer_instance

/-- A lower bound has the least rank. -/
instance HasRank.lockLevelLb (γ : GName) (ℓ : Layer) :
    HasRank (Lantana.lockLevelLb (PROP := IProp GF) γ ℓ) Rank.zero := by
  unfold Lantana.lockLevelLb; infer_instance

end LockLevel

end Lantana
