/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraRegistry
public import Lantana.ToyMach.Ranks.Resources
public import Lantana.Trace.Ranks.CrashRegistry

/-! # The ranks of an era's crash registry

In the tower, the labels of the eras' groups are those of the least rank, and the content of a
promise is stored under its native label (`eraLabels`).  The two parts of the link have the least
rank (`secLink_hasRank`, `devLink_hasRank`), so the eras' groups are ranked (`eraSpec_ranked`). -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris NoStepIndex

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF.G] [TemporalGS Expr State Event GF.I GF.G]
  [ToyGS GF.G]

instance secLink_hasRank (g : Nat) (tags : OblMap Promise) :
    HasRank (secLink (PROP := IProp GF) g tags) Rank.zero := by
  unfold secLink
  infer_instance

instance devLink_hasRank (g : Nat) (tags : OblMap Promise) :
    HasRank (devLink (PROP := IProp GF) g tags) Rank.zero := by
  unfold devLink
  infer_instance

/-- The labels of the eras' groups in the tower: those of the least rank; the content of a
promise, of the least rank, is stored under its native label. -/
instance eraLabels : EraLabels (IProp GF) where
  labels c := c.1 ≤ Rank.zero
  label g t k := ⟨Rank.zero, .inl (repr Rank.zero (eraPromiseContent (PROP := IProp GF) g t k))⟩
  stored _ _ _ := Stored.native
  label_mem _ _ _ := Rank.le_rfl

instance eraSpec_ranked (g : Nat) : (eraSpec (PROP := IProp GF) g).Ranked where
  labels_iff _ := .rfl
  link_hasRank _ := by unfold eraSpec; infer_instance
  dead_hasRank := by unfold eraSpec; infer_instance

end Lantana.ToyMach
