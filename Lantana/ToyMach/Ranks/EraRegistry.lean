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
rank (`secLink_hasRank`, `devLink_hasRank`), so the eras' groups are ranked (`eraSpec_ranked`).
The guarantees of the goals of the eras' promises are at the ranks of their resources
(`guar_eraOver_goal`, `guar_storesSnap_flagStored`, `guar_outSnap_devPops`, …). -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris NoStepIndex

variable {GF : WorldSig} [InvGS GF] [ModelGS_gen Idx GF.G]
  [TemporalGS_gen Expr State Event GF.I GF.G]
  [ToyGS_gen GF.G]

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
instance eraLabels : EraLabels_gen (IProp GF) where
  labels c := c.1 ≤ Rank.zero
  label g t k := ⟨Rank.zero, .inl (repr Rank.zero (eraPromiseContent (PROP := IProp GF) g t k))⟩
  stored _ _ _ := Stored.native
  label_mem _ _ _ := Rank.le_rfl

instance eraSpec_ranked (g : Nat) : (eraSpec (PROP := IProp GF) g).Ranked where
  labels_iff _ := .rfl
  link_hasRank _ := by unfold eraSpec; infer_instance
  dead_hasRank := by unfold eraSpec; infer_instance

/-! ## The guarantees at the ranks of their resources -/

section Guarantees

open scoped Lantana.TrProp

/-- Every formula guarantees the left reading of a promise of the era. -/
theorem guar_eraSpec_left (g : Nat) (t : Promise) (P : IProp GF) {r : GF.I} [HasRank P r] :
    ⊢ P ⊨ₜ (eraSpec (PROP := IProp GF) g).left t :=
  guarAt_eraSpec_left g t P

/-- An era that is over guarantees the goal of each of its promises. -/
theorem guar_eraOver_goal (g : Nat) (t : Promise) :
    ⊢@{IProp GF} eraOver g ⊨ₜ (eraSpec (PROP := IProp GF) g).goal t :=
  guarAt_eraOver_goal g t

/-- The record of the halted secondary guarantees the goal of the secondary's promise. -/
theorem guar_hartHalted_secHalts (g : Nat) :
    ⊢@{IProp GF} hartHalted (3 * g + 2) g .secondary ⊨ₜ
      (eraSpec (PROP := IProp GF) g).goal .secHalts :=
  guarAt_hartHalted_secHalts g

/-- A snapshot of an era's stores that holds the flag guarantees the goal of the flag's
promise. -/
theorem guar_storesSnap_flagStored (g : Nat) (γs : EraNames) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ storesSnap γs [0, 1]) ⊨ₜ
      (eraSpec (PROP := IProp GF) g).goal .flagStored :=
  guarAt_storesSnap_flagStored g γs

/-- A snapshot of the bytes an era has emitted guarantees that, while the era is live, they begin
with the snapshot, or that the era is over. -/
theorem guar_outSnap (g : Nat) (γs : EraNames) (bs : List Nat) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ outSnap γs bs) ⊨ₜ
      TrProp.stateEvents fun σ es _ => (σ.Live g ∧ bs <+: openBytes es) ∨ g < σ.gen :=
  guarAt_outSnap g γs bs

/-- A snapshot of more than `m` bytes an era has emitted guarantees the goal of the device's
promise `devPops m`. -/
theorem guar_outSnap_devPops {g m : Nat} {γs : EraNames} {bs : List Nat} (hm : m < bs.length) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ outSnap γs bs) ⊨ₜ
      (eraSpec (PROP := IProp GF) g).goal (.devPops m) :=
  guarAt_outSnap_devPops hm

/-- Half of an era's queue at the empty queue guarantees the goal of the device's promise
`devPops m`. -/
theorem guar_queueVar_devPops {g m : Nat} {γs : EraNames} :
    ⊢@{IProp GF} iprop(eraName g γs ∗ queueVar γs []) ⊨ₜ
      (eraSpec (PROP := IProp GF) g).goal (.devPops m) :=
  guarAt_queueVar_devPops

end Guarantees

end Lantana.ToyMach
