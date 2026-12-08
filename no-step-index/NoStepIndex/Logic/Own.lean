/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Logic.Instance

/-! # Ownership, frame-preserving updates and soundness

The laws of `Pred.ownM` (the index-free analogues of those of `UPred.ownM` in
`Iris/Instances/UPred/Instance.lean`), the basic update of frame-preserving updates
(`bupd_ownM_update`, `bupd_ownM_updateP`), and soundness (`pure_soundness`, `bupd_soundness`,
`consistency`).

The basic update of `Pred M` quantifies over frames with the non-indexed validity `✓`. A
deterministic update `x ~~> y` (`Iris/Algebra/Updates.lean`) preserves `✓` at every index, hence
`✓` itself, so `bupd_ownM_update` holds for every algebra. A non-deterministic update `x ~~>: Φ`
may choose a different result at each index; `bupd_ownM_updateP` therefore assumes a discrete
algebra (`[ORA.Discrete M]`), and `bupd_ownM_updateP_of_valid` states the law for any algebra
with the update phrased with `✓`. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA

variable {M : Type _} [UORA M]

namespace Pred

/-! ## Ownership -/

/-- Ownership of a composition is the separating conjunction of the ownerships. -/
theorem ownM_op (a b : M) : ownM (a • b) ⊣⊢ ownM a ∗ ownM b := by
  constructor
  · intro x ⟨hx, h⟩
    have hab : ✓ (a • b) := valid_of_ord h hx
    exact ⟨hx, a, b, h, ⟨valid_op_left hab, ord_refl a⟩, ⟨valid_op_right a b hab, ord_refl b⟩⟩
  · intro x ⟨hx, x1, x2, h, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hx, ord_trans (op_mono_ord h1 h2) h⟩

/-- Owned resources are valid. -/
theorem ownM_valid (a : M) : ownM a ⊢ ⌜✓ a⌝ := fun _ ⟨hx, h⟩ => ⟨valid_of_ord h hx, hx⟩

/-- Invalid resources cannot be owned. -/
theorem ownM_invalid (a : M) (h : ¬ ✓ a) : ownM a ⊢ False :=
  fun x hx => ⟨h ((ownM_valid a x hx).1), hx.1⟩

/-- Ownership is antitone in the order. -/
theorem ownM_ord_mono {a b : M} (h : b ≼ₒ a) : ownM a ⊢ ownM b :=
  fun _ ⟨hx, ha⟩ => ⟨hx, ord_trans h ha⟩

/-- Ownership is antitone in the extension inclusion, for affine algebras. -/
theorem ownM_mono [IncOrd M] {a b : M} (h : b ≼ a) : ownM a ⊢ ownM b :=
  ownM_ord_mono (IncOrd.inc_ord h)

/-- Ownership of the unit is `emp`. -/
theorem ownM_unit_emp : ownM unit ⊣⊢@{Pred M} emp := .rfl

/-- In an affine algebra the unit is always owned, persistently. -/
theorem ownM_unit [IncOrd M] (P : Pred M) : P ⊢ □ ownM (unit : M) :=
  fun _ h => ⟨⟨P.holds_valid h, IncOrd.inc_ord inc_unit⟩, P.holds_valid h,
    emp_holds_core (P.holds_valid h)⟩

/-- The core of an owned resource is owned persistently. -/
theorem persistently_ownM_core (a : M) : ownM a ⊢ <pers> ownM (core a) :=
  fun _ ⟨hx, h⟩ => ⟨hx, valid_core hx, core_mono_ord h⟩

/-- The core of an owned resource is owned intuitionistically, in an affine algebra. -/
theorem intuitionistically_ownM_core [IncOrd M] (a : M) : ownM a ⊢ □ ownM (core a) :=
  fun x h => ⟨⟨h.1, IncOrd.inc_ord inc_unit⟩, persistently_ownM_core a x h⟩

/-- Ownership of a resource that is its own core is persistent. -/
instance ownM_persistent (a : M) [CoreId a] : Persistent (ownM a) where
  persistent x h := by
    have h' := persistently_ownM_core a x h
    rwa [core_eqv_self] at h'

/-! ## Frame-preserving updates -/

/-- A non-deterministic frame-preserving update, phrased with the non-indexed validity, is a
basic update of ownership. -/
theorem bupd_ownM_updateP_of_valid {x : M} {Φ : M → Prop}
    (hup : ∀ z, ✓ (x • z) → ∃ y, Φ y ∧ ✓ (y • z)) : ownM x ⊢ |==> ∃ y, ⌜Φ y⌝ ∧ ownM y := by
  intro w ⟨hw, hxw⟩
  refine ⟨hw, fun f hf => ?_⟩
  obtain ⟨y, hΦ, hy⟩ := hup f (valid_of_ord (op_mono_left_ord f hxw) hf)
  have hy' : ✓ y := valid_op_left hy
  exact ⟨y, hy, exists_holds.2 ⟨y, ⟨hΦ, hy'⟩, hy', ord_refl y⟩⟩

/-- A non-deterministic frame-preserving update is a basic update of ownership, for a discrete
algebra. -/
theorem bupd_ownM_updateP [ORA.Discrete M] (x : M) (Φ : M → Prop) :
    (x ~~>: Φ) → ownM x ⊢ |==> ∃ y, ⌜Φ y⌝ ∧ ownM y :=
  fun hup => bupd_ownM_updateP_of_valid (UpdateP.discrete_total.mp hup)

/-- A frame-preserving update is a basic update of ownership. -/
theorem bupd_ownM_update {x y : M} (hup : x ~~> y) : ownM x ⊢ |==> ownM y := by
  intro w ⟨hw, hxw⟩
  refine ⟨hw, fun f hf => ?_⟩
  have hxf : ✓ (x • f) := valid_of_ord (op_mono_left_ord f hxw) hf
  have hyf : ✓ (y • f) := valid_iff_validN.mpr fun n => Update.total.mp hup n f hxf.validN
  exact ⟨y, hyf, valid_op_left hyf, ord_refl y⟩

/-! ## Soundness -/

/-- A proposition is valid (holds under no hypotheses) iff it holds at the unit. -/
theorem emp_entails_iff {P : Pred M} : (⊢ P) ↔ P.holds unit :=
  ⟨fun h => h unit ⟨unit_valid, ord_refl _⟩, fun h _ ⟨hx, hu⟩ => P.mono h hu hx⟩

/-- A valid basic update holds somewhere. -/
theorem exists_holds_of_bupd {P : Pred M} (h : ⊢ |==> P) : ∃ x, P.holds x := by
  obtain ⟨_, hP⟩ := emp_entails_iff.1 h
  obtain ⟨x, _, hx⟩ := hP unit (by rw [unit_left_id]; exact unit_valid)
  exact ⟨x, hx⟩

/-- Soundness of the pure embedding. -/
theorem pure_soundness {φ : Prop} : (⊢ (⌜φ⌝ : Pred M)) → φ :=
  fun h => (emp_entails_iff.1 h).1

/-- Soundness of the basic update. -/
theorem bupd_soundness {φ : Prop} : (⊢ (|==> ⌜φ⌝ : Pred M)) → φ :=
  fun h => (exists_holds_of_bupd h).elim fun _ hx => hx.1

/-- The logic is consistent. -/
theorem consistency : ¬ (⊢ (False : Pred M)) := pure_soundness

end Pred

end NoStepIndex
