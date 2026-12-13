/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Invariants
public import Lantana.ToyMach.Ranks.EraRegistry

/-! # The ranks of the invariants of the safety properties

In the tower, the contents on what was sent and on the reservation have the least rank, so their
invariant and their "always" formula, stored natively, have the rank above it
(`sendInv_hasRank`, `resvAlways_hasRank`); the global content has the second rank above the least
and the global formula the third (`toyContent_hasRank`, `toyAlways_hasRank`).  The contents
guarantee their readings at their ranks (`guar_resvContent`, `guar_toyContent`). -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris NoStepIndex

variable {GF : WorldSig} [InvGS GF] [ModelGS_gen Idx GF.G]
  [TemporalGS_gen Expr State Event GF.I GF.G]
  [ToyGS_gen GF.G]

instance sentVar_hasRank (γ : GName) (bs : List Nat) :
    HasRank (sentVar (PROP := IProp GF) γ bs) Rank.zero := by
  unfold sentVar
  infer_instance

instance sendContent_hasRank (γs : EraNames) (γ : GName) :
    HasRank (sendContent (PROP := IProp GF) γs γ) Rank.zero := by
  unfold sendContent
  infer_instance

instance sendInv_hasRank (g : Nat) (γs : EraNames) (γ : GName) :
    HasRank (sendInv (PROP := IProp GF) g γs γ) (Rank.succ Rank.zero) := by
  unfold sendInv
  infer_instance

instance resvContent_hasRank (g : Nat) (γs : EraNames) :
    HasRank (resvContent (PROP := IProp GF) g γs) Rank.zero := by
  unfold resvContent
  infer_instance

instance resvAlways_hasRank (g : Nat) (γs : EraNames) :
    HasRank (resvAlways (PROP := IProp GF) g γs) (Rank.succ Rank.zero) := by
  unfold resvAlways
  infer_instance

open scoped Lantana.TrProp in
/-- The reservation's content guarantees its reading, a state fact. -/
theorem guar_resvContent (g : Nat) (γs : EraNames) :
    ⊢@{IProp GF} resvContent g γs ⊨ₜ resvSpec g :=
  guarAt_resvContent g γs

instance toyContent_hasRank :
    HasRank (toyContent (PROP := IProp GF)) (Rank.succ (Rank.succ Rank.zero)) := by
  unfold toyContent
  infer_instance

instance toyAlways_hasRank :
    HasRank (toyAlways (PROP := IProp GF)) (Rank.succ (Rank.succ (Rank.succ Rank.zero))) := by
  unfold toyAlways
  infer_instance

open scoped Lantana.TrProp in
/-- The global content guarantees its reading. -/
theorem guar_toyContent : ⊢@{IProp GF} toyContent ⊨ₜ toySpec :=
  guarAt_toyContent

end Lantana.ToyMach
