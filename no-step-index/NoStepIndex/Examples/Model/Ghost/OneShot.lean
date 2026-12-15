import Iris.Algebra.CMRA
import Iris.Algebra.Csum
import Iris.Algebra.Excl

/-! # A one-shot cell

`OneShot` is the resource algebra of a one-shot token, the library's
`Option (Csum (Excl Unit) Unit)`:

* `OneShot.empty`, the unit (`none`);
* `OneShot.pending`, exclusive (`Excl` on the left of the sum);
* `OneShot.shot`, persistent (`Unit` on the right of the sum: `shot • shot = shot`, it is its own
  core);
* every other composition of non-units (`pending • pending`, `pending • shot`) is invalid.

A frame compatible with a pending token is compatible with a shot one
(`OneShot.valid_shot_op_of_valid_op`), so a pending token may be shot. The order is the extension
order (`OneShot.instIsInc`). -/

noncomputable section

namespace NoStepIndex
open Iris

/-- The one-shot cell, the library's `Option (Csum (Excl Unit) Unit)`. It is a definition with
its own instances, so that instance terms stay small. -/
def Ghost.OneShot : Type := Option (Csum (Excl Unit) Unit)

namespace Ghost.OneShot

/-- `OneShot` is a unital resource algebra, with unit `empty`. -/
instance instUCMRA : UCMRA OneShot :=
  inferInstanceAs (UCMRA (Option (Csum (Excl Unit) Unit)))

/-- The order of `OneShot` is the extension order. -/
instance instIsInc : IsInc OneShot :=
  inferInstanceAs (IsInc (Option (Csum (Excl Unit) Unit)))

/-- The unit: no token. -/
def empty : OneShot := none

/-- The pending token (exclusive). -/
def pending : OneShot := some (.inl (.excl ()))

/-- The shot token (persistent). -/
def shot : OneShot := some (.inr ())

variable {x y z : OneShot}

/-- `shot` is its own core. -/
instance shot_coreId : ORA.CoreId shot := ⟨rfl⟩

/-- A pending token is not shot. -/
theorem not_valid_pending_op_shot : ¬✓ (pending • shot) := id

/-- A frame compatible with a pending or shot token is compatible with a shot one. -/
theorem valid_shot_op_of_valid_op (hx : x = pending ∨ x = shot) (h : ✓ (x • z)) :
    ✓ (shot • z) := by
  rcases hx with rfl | rfl <;> rcases z with _ | ((_ | _) | _ | _) <;>
    first | trivial | exact h.elim

/-- Shooting the pending token is a frame-preserving update. -/
theorem pending_shot : pending ~~> shot := by
  intro n mz h
  cases mz with
  | none => exact valid_shot_op_of_valid_op (z := empty) (.inl rfl) h
  | some z => exact valid_shot_op_of_valid_op (.inl rfl) h

/-- The only frame compatible with a pending token is the unit. -/
theorem eq_empty_of_valid_pending_op (h : ✓ (pending • z)) : z = empty := by
  rcases z with _ | ((_ | _) | _ | _)
  · rfl
  all_goals exact h.elim

/-- The only valid element above a pending token is the pending token. -/
theorem eq_pending_of_ord (h : pending ≼ₒ y) (hy : ✓ y) : y = pending := by
  obtain ⟨z, rfl⟩ := inc_iff_ord.mpr h
  rw [eq_empty_of_valid_pending_op hy]
  rfl

/-- The only valid element above a shot token is the shot token. -/
theorem eq_shot_of_ord (h : shot ≼ₒ y) (hy : ✓ y) : y = shot := by
  obtain ⟨z, rfl⟩ := inc_iff_ord.mpr h
  rcases z with _ | ((_ | _) | _ | _)
  · rfl
  all_goals first | rfl | exact hy.elim

end Ghost.OneShot

end NoStepIndex

end
