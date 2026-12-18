module

public import Iris.Algebra.CMRA
public import Iris.Algebra.Excl
public import Iris.Algebra.Agree
public import Iris.Algebra.Csum
public import Iris.Algebra.Updates

/-! # The resource of one cell

`Cell K`, the resource of one cell of a registry for any type `K` of labels: a one-shot label
(pending, then a label agreed for ever) and two exclusive tokens, a disabled one and an enabled
one. The tower keeps the disabled token of a cell in that cell, and the enabled token of a name
in the cell of that name at the rank zero (`Model/InvTower/Registry.lean`). It is built from
library algebras, so it is a discrete unital resource algebra by instance search; the laws here
are all that the invariant library needs of a cell. A cell for every name makes the cells of a
rank (`Model/Inv/Cells.lean`). -/

@[expose] public section

namespace NoStepIndex
open Iris

universe u

/-- The resource of one cell with labels in `K`: a one-shot label, a disabled token and an
enabled token. -/
abbrev Cell (K : Type u) : Type u :=
  Option (Csum (Excl Unit) (Agree (DiscreteO K))) × Option (Excl Unit) × Option (Excl Unit)

namespace Cell

variable {K : Type u}

/-- An unregistered cell: the label is pending, and the disabled token is held. -/
def fresh : Cell K := (some (.inl (.excl ())), some (.excl ()), none)

/-- The cell carries the label `c` (persistent). -/
def tag (c : K) : Cell K := (some (.inr (toAgree ⟨c⟩)), none, none)

/-- The disabled token of the cell. -/
def dis : Cell K := (none, some (.excl ()), none)

/-- The enabled token of a name, kept in a cell of that name. -/
def en : Cell K := (none, none, some (.excl ()))

instance (c : K) : ORA.CoreId (tag c) := ⟨rfl⟩

theorem tag_op_tag (c : K) : tag c • tag c = tag c := ORA.op_self (tag c)

theorem tag_agree {c c' : K} (h : ✓ (tag c • tag c')) : c = c' := by
  have h₁ : ✓ (toAgree (⟨c⟩ : DiscreteO K) • toAgree (⟨c'⟩ : DiscreteO K)) := h.1
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h₁)

theorem eq_of_tag_inc_tag {c c' : K} (h : tag c ≼ tag c') : c = c' := by
  obtain ⟨z, hz⟩ := h
  refine tag_agree ?_
  rw [hz, ORA.assoc', tag_op_tag, ← hz]
  exact ⟨Agree.toAgree_valid, trivial, trivial⟩

theorem not_tag_ord_unit (c : K) : ¬tag c ≼ₒ (ORA.unit : Cell K) :=
  fun h => Iris.Option.not_some_ord_none h.1

theorem not_valid_fresh_op_tag (c : K) : ¬✓ (fresh • tag c) := fun h => h.1

theorem not_valid_fresh_op_fresh : ¬✓ (fresh • fresh : Cell K) := fun h => h.1

theorem not_valid_dis_op_dis : ¬✓ (dis • dis : Cell K) := fun h => h.2.1

theorem not_valid_en_op_en : ¬✓ (en • en : Cell K) := fun h => h.2.2

theorem tag_valid (c : K) : ✓ tag c := ⟨Agree.toAgree_valid, trivial, trivial⟩

theorem fresh_op_en_valid : ✓ (fresh • en : Cell K) := ⟨trivial, trivial, trivial⟩

theorem fresh_update_tag (c : K) : fresh ~~> tag c • dis := by
  refine Update.prod fresh ?_ ?_
  · exact Update.option _ _ (Update.exclusive Agree.toAgree_valid)
  · exact Update.id

end Cell

end NoStepIndex

end
