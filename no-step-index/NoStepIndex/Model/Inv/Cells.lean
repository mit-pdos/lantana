module

public import Iris.Algebra.Functions
public import NoStepIndex.Model.Inv.Cell
public import NoStepIndex.Model.Inv.Registry

/-! # A cell for every name

`Cells K`, a cell (`Model/Inv/Cell.lean`) for every name, a natural number, over the labels `K`;
the tower owns it at every rank (`Model/InvTower/Registry.lean`), and the flat world of the
examples once (`Examples/Model/Inv/Flat.lean`). `Cells.en E`, the enabled tokens of the names in
`E`, and `Cells.pend S A`, the unregistered cells of the names of `S` outside `A`, have the laws
that the registry asks of its masks and domains. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris ORA Iris.Std.LawfulSet
open ORA (unit)

universe u

/-- A cell for every name, a natural number: the cells of one rank of the tower. -/
abbrev Cells (K : Type u) : Type u := Nat → Cell K

/-- The algebra of the cells, given once: the ghost state of invariants is made of cells, so the
type of every carrier of a world with invariants mentions it, and instance search would build it
from its parts at each mention. -/
instance (priority := high) Cells.instUCMRA {K : Type u} : UCMRA (Cells K) := inferInstance

namespace Cells

variable {K : Type u}

/-- The cells that hold `x` at the cell of the name `i` and the unit elsewhere: Iris-Lean's
`discreteFunSingleton`, an `abbrev` that fixes its family of algebras, so that its laws apply. -/
abbrev single (i : Nat) (x : Cell K) : Cells K := discreteFunSingleton i x

open Classical in
/-- The enabled tokens of the names in `E`. -/
def en (E : NSet Nat) : Cells K := fun i => if i ∈ E then Cell.en else unit

open Classical in
/-- The cell of every name of `S` outside `A` is unregistered. -/
def pend (S A : NSet Nat) : Cells K := fun i => if i ∈ S ∧ i ∉ A then Cell.fresh else unit

variable {E₁ E₂ S S' A A' : NSet Nat} {i : Nat}

open Classical in
theorem en_apply (E : NSet Nat) (i : Nat) :
    (en E : Cells K) i = if i ∈ E then Cell.en else unit := rfl

open Classical in
theorem pend_apply (S A : NSet Nat) (i : Nat) :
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
