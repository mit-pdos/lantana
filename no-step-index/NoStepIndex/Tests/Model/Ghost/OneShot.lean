module

public import Iris.Algebra.CMRA
public import Iris.Algebra.Csum
public import Iris.Algebra.Excl
public import Iris.ProofMode
public import NoStepIndex.Model.Ghost.Base

/-! # A one-shot cell

`OneShot` is the resource algebra of a one-shot token, `Option (Csum (Excl Unit) Unit)`: the unit
`empty`, the exclusive `pending` and the persistent `shot`; every other composition of non-units
is invalid. A frame compatible with a pending token is compatible with a shot one, so a pending
token may be shot (`pending_shot`). In a world whose base is the cell, the token pending or shot
(`tokState`) is shot by a basic update (`tokState_shot`). -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

universe u

/-- The one-shot cell, the library's `Option (Csum (Excl Unit) Unit)`. It is a definition with
its own instances, so that instance terms stay small. -/
def Tests.Model.Ghost.OneShot : Type := Option (Csum (Excl Unit) Unit)

namespace Tests.Model.Ghost.OneShot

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

theorem not_valid_pending_op_shot : ¬✓ (pending • shot) := id

theorem valid_shot_op_of_valid_op (hx : x = pending ∨ x = shot) (h : ✓ (x • z)) :
    ✓ (shot • z) := by
  rcases hx with rfl | rfl <;> rcases z with _ | ((_ | _) | _ | _) <;> trivial

theorem pending_shot : pending ~~> shot := by
  intro n mz h
  cases mz with
  | none => exact valid_shot_op_of_valid_op (z := empty) (.inl rfl) h
  | some z => exact valid_shot_op_of_valid_op (.inl rfl) h

theorem eq_empty_of_valid_pending_op (h : ✓ (pending • z)) : z = empty := by
  rcases z with _ | ((_ | _) | _ | _)
  · rfl
  all_goals exact h.elim

theorem eq_pending_of_ord (h : pending ≼ₒ y) (hy : ✓ y) : y = pending := by
  obtain ⟨z, rfl⟩ := inc_iff_ord.mpr h
  rw [eq_empty_of_valid_pending_op hy]
  rfl

theorem eq_shot_of_ord (h : shot ≼ₒ y) (hy : ✓ y) : y = shot := by
  obtain ⟨z, rfl⟩ := inc_iff_ord.mpr h
  rcases z with _ | ((_ | _) | _ | _)
  · rfl
  all_goals first | rfl | exact hy.elim

section Token
variable {I : Type u} [Rank I] {GF : Type u → Type u} [∀ X, UCMRA (GF X)]

/-- The token, pending or shot, in a world whose base is the cell. -/
abbrev tokState : IProp I OneShot GF := iprop(ownBase pending ∨ ownBase shot)

theorem tokState_shot : (tokState : IProp I OneShot GF) ⊢ |==> ownBase shot := by
  iintro (Hp | #Hs)
  · iapply ownOf_update pending_shot $$ Hp
  · imodintro; iexact Hs

end Token

end Tests.Model.Ghost.OneShot

end NoStepIndex

end
