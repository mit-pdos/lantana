import Iris.Algebra.CMRA
import Iris.Algebra.Excl
import Iris.Algebra.Agree
import Iris.Algebra.Csum
import Iris.Algebra.Updates

/-! # The registry cell of one invariant name

`Cell K` is the resource of one invariant name, for an arbitrary type `K` of labels. It has
three independent components:

* a one-shot label: pending (exclusive) until it is set, then a label `c : K`, agreed for ever
  (agreement is Leibniz equality: `K` carries no structure);
* a disabled token (exclusive);
* an enabled token (exclusive).

It is built from library algebras,
`Option (Csum (Excl Unit) (Agree (DiscreteO K))) × Option (Excl Unit) × Option (Excl Unit)`,
so it is a discrete unital resource algebra by instance search. The named elements are
`Cell.fresh` (the state of an unregistered name: pending label and disabled token),
`Cell.tag c`, `Cell.dis` and `Cell.en`; the laws below are all the invariant library needs of a
cell, and the allocation update `Cell.fresh ~~> Cell.tag c • Cell.dis` sets the label. -/

noncomputable section

namespace NoStepIndex
open Iris

universe u

/-- The registry cell of one invariant name with labels in `K`: a one-shot label, a disabled
token and an enabled token. -/
abbrev Cell (K : Type u) : Type u :=
  Option (Csum (Excl Unit) (Agree (DiscreteO K))) × Option (Excl Unit) × Option (Excl Unit)

example (K : Type u) : UCMRA (Cell K) := inferInstance
example (K : Type u) : ORA.Discrete (Cell K) := inferInstance

namespace Cell

variable {K : Type u}

/-- An unregistered name: the label is pending, and the disabled token is held. -/
def fresh : Cell K := (some (.inl (.excl ())), some (.excl ()), none)

/-- The name carries the label `c` (persistent). -/
def tag (c : K) : Cell K := (some (.inr (toAgree ⟨c⟩)), none, none)

/-- The disabled token of the name. -/
def dis : Cell K := (none, some (.excl ()), none)

/-- The enabled token of the name. -/
def en : Cell K := (none, none, some (.excl ()))

/-- A label is persistent: it is its own core. -/
instance (c : K) : ORA.CoreId (tag c) := ⟨rfl⟩

/-- A label is duplicable. -/
theorem tag_op_tag (c : K) : tag c • tag c = tag c := ORA.op_self (tag c)

/-- Two labels of one name agree. -/
theorem tag_agree {c c' : K} (h : ✓ (tag c • tag c')) : c = c' := by
  have h₁ : ✓ (Iris.toAgree (⟨c⟩ : DiscreteO K) • Iris.toAgree (⟨c'⟩ : DiscreteO K)) := h.1
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h₁)

theorem fresh_op_tag_not_valid (c : K) : ¬✓ (fresh • tag c) := fun h => h.1

theorem fresh_op_dis_not_valid : ¬✓ (fresh • dis : Cell K) := fun h => h.2.1

theorem dis_op_dis_not_valid : ¬✓ (dis • dis : Cell K) := fun h => h.2.1

theorem en_op_en_not_valid : ¬✓ (en • en : Cell K) := fun h => h.2.2

theorem fresh_valid : ✓ (fresh : Cell K) := ⟨trivial, trivial, trivial⟩

theorem tag_valid (c : K) : ✓ tag c := ⟨Agree.toAgree_valid, trivial, trivial⟩

theorem dis_valid : ✓ (dis : Cell K) := ⟨trivial, trivial, trivial⟩

theorem en_valid : ✓ (en : Cell K) := ⟨trivial, trivial, trivial⟩

theorem tag_op_dis_valid (c : K) : ✓ (tag c • dis) := ⟨Agree.toAgree_valid, trivial, trivial⟩

/-- Allocation: an unregistered name receives a label, keeping its disabled token. -/
theorem fresh_update_tag (c : K) : fresh ~~> tag c • dis := by
  refine Update.prod fresh ?_ ?_
  · exact Update.option _ _ (Update.exclusive Agree.toAgree_valid)
  · exact Update.id

end Cell

end NoStepIndex

end
