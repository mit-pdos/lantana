module

public import Iris.Algebra.CMRA
public import Iris.Algebra.Excl
public import Iris.Algebra.Agree
public import Iris.Algebra.Csum
public import Iris.Algebra.Updates
public import Iris.Algebra.Functions
public import NoStepIndex.Model.Inv.Bound

/-! # The resource algebra of the cells

`Cell K`, the resource of one cell for any type `K` of labels: a one-shot label (pending, then a
label agreed for ever) and two exclusive tokens, a disabled one and an enabled one. `Cells K`, a
cell for every name: the ghost state of invariants at one rank (`RegF`, `Model/Inv/WSat.lean`).
The tower keeps the label and the disabled token of the cell `(r, i)` at the name `i` of the
cells of rank `r`, and the enabled token of the name `i` at the name `i` of the cells of the rank
zero. `Cells.en E`, the enabled tokens of the names in `E`, and `Cells.pend S A`, the
unregistered cells of the names of `S` outside `A`, are what the masks and world satisfaction
own. The algebras are built from library algebras, so they are discrete unital resource algebras
by instance search; the laws here are all that the atoms of invariants need of them. They are
facts about the algebra alone, for any type of labels. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris ORA Iris.Std.LawfulSet
open ORA (unit)

universe u

/-! ## One cell -/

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

/-! ## A cell for every name -/

/-- A cell for every name: the cells of one rank of the tower. -/
abbrev Cells (K : Type u) : Type u := Name → Cell K

/-- The algebra of the cells, given once: the ghost state of invariants is made of cells, so the
type of every carrier of a world with invariants mentions it, and instance search would build it
from its parts at each mention. -/
instance (priority := high) Cells.instUCMRA {K : Type u} : UCMRA (Cells K) := inferInstance

namespace Cells

variable {K : Type u}

/-- The cells that hold `x` at the cell of the name `i` and the unit elsewhere: Iris-Lean's
`discreteFunSingleton`, an `abbrev` that fixes its family of algebras, so that its laws apply. -/
abbrev single (i : Name) (x : Cell K) : Cells K := discreteFunSingleton i x

open Classical in
/-- The enabled tokens of the names in `E`. -/
def en (E : NSet Name) : Cells K := fun i => if i ∈ E then Cell.en else unit

open Classical in
/-- The cell of every name of `S` outside `A` is unregistered. -/
def pend (S A : NSet Name) : Cells K := fun i => if i ∈ S ∧ i ∉ A then Cell.fresh else unit

variable {E₁ E₂ S S' A A' : NSet Name} {i : Name}

open Classical in
theorem en_apply (E : NSet Name) (i : Name) :
    (en E : Cells K) i = if i ∈ E then Cell.en else unit := rfl

open Classical in
theorem pend_apply (S A : NSet Name) (i : Name) :
    (pend S A : Cells K) i = if i ∈ S ∧ i ∉ A then Cell.fresh else unit := rfl

theorem en_union (h : E₁ ## E₂) : (en (E₁ ∪ E₂) : Cells K) = en E₁ • en E₂ := by
  funext i
  rw [DiscreteFun.op_apply, en_apply, en_apply, en_apply]
  by_cases h₁ : i ∈ E₁ <;> by_cases h₂ : i ∈ E₂
  · exact (h _ ⟨h₁, h₂⟩).elim
  all_goals simp [mem_union, h₁, h₂, unit_left_id, unit_right_id]

theorem disjoint_of_valid_en (hv : ✓ (en E₁ • en E₂ : Cells K)) : E₁ ## E₂ :=
  fun i ⟨h₁, h₂⟩ => by
    have : ✓ ((en E₁ : Cells K) i • en E₂ i) := hv i
    rw [en_apply, en_apply, ite_eq_left h₁, ite_eq_left h₂] at this
    exact Cell.not_valid_en_op_en this

theorem pend_congr (h : ∀ i ∈ S, i ∈ A ↔ i ∈ A') : (pend S A : Cells K) = pend S A' := by
  funext i
  rw [pend_apply, pend_apply]
  by_cases hS : i ∈ S
  · rw [h _ hS]
  · rw [ite_eq_right (fun h => hS h.1), ite_eq_right (fun h => hS h.1)]

theorem pend_union (h : S ## S') : (pend (S ∪ S') A : Cells K) = pend S A • pend S' A := by
  funext i
  rw [DiscreteFun.op_apply, pend_apply, pend_apply, pend_apply]
  by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ S'
  · exact (h _ ⟨h₁, h₂⟩).elim
  all_goals by_cases hA : i ∈ A <;> simp [mem_union, h₁, h₂, hA, unit_left_id, unit_right_id]

theorem mem_of_valid_pend_op_tag {c : K} (hS : i ∈ S)
    (hv : ✓ (pend S A • single i (Cell.tag c))) : i ∈ A := by
  refine Classical.byContradiction fun hA => ?_
  have := hv i
  rw [DiscreteFun.op_apply, pend_apply, ite_eq_left ⟨hS, hA⟩] at this
  simp only [discreteFunSingleton_self] at this
  exact Cell.not_valid_fresh_op_tag c this

theorem pend_eq_op_single (hS : i ∈ S) (hA : i ∉ A) :
    (pend S A : Cells K) = pend S (A ∪ {i}) • single i Cell.fresh := by
  funext j
  rw [DiscreteFun.op_apply, pend_apply, pend_apply]
  by_cases hj : j = i
  · subst hj
    simp only [discreteFunSingleton_self]
    rw [ite_eq_left ⟨hS, hA⟩,
      ite_eq_right (fun h => h.2 (mem_union.2 (.inr (mem_singleton.2 rfl)))), unit_left_id]
  · simp only [discreteFunSingleton_of_ne _ (Ne.symm hj)]
    rw [unit_right_id]
    congr 1
    simp only [mem_union, mem_singleton, hj, or_false]

end Cells

end NoStepIndex

end
