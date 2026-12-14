import NoStepIndex.Model.Logic.BI

/-! # Ownership, updates and soundness

The laws of `Pred.ownM` (the index-free analogues of those of `UPred.ownM` in
`Iris/Instances/UPred/Instance.lean`), the basic update of ownership, and soundness
(`pure_soundness`, `bupd_soundness`, `consistency`).

Updates are stated for the validity without an index, as the basic update of `Pred M` is:
`UpdV x P` says that every frame that is valid with `x` is valid with some `y` in `P`. An update
is a basic update of ownership for any algebra, with no discreteness (`bupd_ownM_updV`). A
frame-preserving update `x ~~> y` of Iris-Lean (`Iris/Algebra/Updates.lean`) preserves `✓` at
every index, hence `✓` itself, so it is one (`UpdV.of_update`, `bupd_ownM_update`). -/

namespace NoStepIndex
open Iris Iris.BI ORA

variable {M : Type _} [UORA M]

/-- Every frame that is valid with `x` is valid with some `y` in `P`. -/
def UpdV (x : M) (P : M → Prop) : Prop := ∀ z, ✓ (x • z) → ∃ y, P y ∧ ✓ (y • z)

/-- A frame-preserving update is one. -/
theorem UpdV.of_update {x y : M} (h : x ~~> y) : UpdV x (· = y) :=
  fun z hz => ⟨y, rfl, valid_iff_validN.mpr fun n => Update.total.mp h n z hz.validN⟩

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

/-- Ownership of the unit is `emp`. -/
theorem ownM_unit_emp : ownM unit ⊣⊢@{Pred M} emp := .rfl

/-- The core of an owned resource is owned persistently. -/
theorem persistently_ownM_core (a : M) : ownM a ⊢ <pers> ownM (core a) :=
  fun _ ⟨hx, h⟩ => ⟨hx, valid_core hx, core_mono_ord h⟩

/-- Ownership of a resource that is its own core is persistent. -/
instance ownM_persistent (a : M) [CoreId a] : Persistent (ownM a) where
  persistent x h := by
    have h' := persistently_ownM_core a x h
    rwa [core_eqv_self] at h'

/-! ## Updates -/

/-- An update is a basic update of ownership. -/
theorem bupd_ownM_updV {x : M} {P : M → Prop} (h : UpdV x P) :
    ownM x ⊢ |==> ∃ y, ⌜P y⌝ ∧ ownM y := by
  intro w ⟨hw, hxw⟩
  refine ⟨hw, fun f hf => ?_⟩
  obtain ⟨y, hP, hy⟩ := h f (valid_of_ord (op_mono_left_ord f hxw) hf)
  have hy' : ✓ y := valid_op_left hy
  exact ⟨y, hy, exists_holds.2 ⟨y, ⟨hP, hy'⟩, hy', ord_refl y⟩⟩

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
