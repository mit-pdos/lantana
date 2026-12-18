module

public import Iris.Algebra.Functions
public import NoStepIndex.Model.Inv.Cell
public import NoStepIndex.Model.Inv.Registry

/-! # The cells of a registry

`Cells K`, a registry cell (`Model/Inv/Cell.lean`) for every name, a natural number, over the
labels `K`; the tower owns it at every rank (`Model/InvTower/Registry.lean`), and the flat world
of the examples once (`Examples/Model/Inv/Flat.lean`). `Cells.en E`, the enabled tokens of the
names in `E`, and `Cells.pend S A`, the unregistered cells of the names of `S` outside `A`, have
the laws that the registry asks of its masks and domains. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris ORA
open ORA (unit)

universe u

/-- The cells of a registry: a cell for every name, a natural number. -/
abbrev Cells (K : Type u) : Type u := Nat → Cell K

/-- The algebra of the cells, given once: the ghost state of invariants is made of cells, so the
type of every carrier of a world with invariants mentions it, and instance search would build it
from its parts at each mention. -/
instance (priority := high) Cells.instUCMRA {K : Type u} : UCMRA (Cells K) := inferInstance

namespace Cells

variable {K : Type u}

/-- The cells that hold `x` at the name `i` and the unit elsewhere: Iris-Lean's
`discreteFunSingleton`, an `abbrev` that fixes its family of algebras, so that its laws apply. -/
abbrev single (i : Nat) (x : Cell K) : Cells K := discreteFunSingleton i x

open Classical in
/-- The enabled tokens of the names in `E`. -/
def en (E : NSet Nat) : Cells K := fun i => if E i then Cell.en else unit

open Classical in
/-- Every name of `S` outside `A` is unregistered. -/
def pend (S A : NSet Nat) : Cells K := fun i => if S i ∧ ¬ A i then Cell.fresh else unit

variable {E₁ E₂ S S' A A' : NSet Nat} {i : Nat}

open Classical in
theorem en_apply (E : NSet Nat) (i : Nat) :
    (en E : Cells K) i = if E i then Cell.en else unit := rfl

open Classical in
theorem pend_apply (S A : NSet Nat) (i : Nat) :
    (pend S A : Cells K) i = if S i ∧ ¬ A i then Cell.fresh else unit := rfl

theorem en_union (h : NSet.Disjoint E₁ E₂) :
    (en (NSet.union E₁ E₂) : Cells K) = en E₁ • en E₂ := by
  funext i
  rw [DiscreteFun.op_apply, en_apply, en_apply, en_apply]
  by_cases h₁ : E₁ i <;> by_cases h₂ : E₂ i
  · exact (h _ h₁ h₂).elim
  all_goals simp [NSet.union, h₁, h₂, unit_left_id, unit_right_id]

theorem disjoint_of_valid_en (hv : ✓ (en E₁ • en E₂ : Cells K)) : NSet.Disjoint E₁ E₂ :=
  fun i h₁ h₂ => by
    have : ✓ ((en E₁ : Cells K) i • en E₂ i) := hv i
    rw [en_apply, en_apply, ite_eq_left h₁, ite_eq_left h₂] at this
    exact Cell.not_valid_en_op_en this

theorem pend_congr (h : ∀ i, S i → (A i ↔ A' i)) : (pend S A : Cells K) = pend S A' := by
  funext i
  rw [pend_apply, pend_apply]
  by_cases hS : S i
  · rw [h _ hS]
  · rw [ite_eq_right (fun h => hS h.1), ite_eq_right (fun h => hS h.1)]

theorem pend_union (h : NSet.Disjoint S S') :
    (pend (NSet.union S S') A : Cells K) = pend S A • pend S' A := by
  funext i
  rw [DiscreteFun.op_apply, pend_apply, pend_apply, pend_apply]
  by_cases h₁ : S i <;> by_cases h₂ : S' i
  · exact (h _ h₁ h₂).elim
  all_goals by_cases hA : A i <;> simp [NSet.union, h₁, h₂, hA, unit_left_id, unit_right_id]

theorem mem_of_valid_pend_op_tag {c : K} (hS : S i)
    (hv : ✓ (pend S A • single i (Cell.tag c))) : A i := by
  refine Classical.byContradiction fun hA => ?_
  have := hv i
  rw [DiscreteFun.op_apply, pend_apply, ite_eq_left ⟨hS, hA⟩] at this
  simp only [discreteFunSingleton_self] at this
  exact Cell.not_valid_fresh_op_tag c this

theorem pend_eq_op_single (hS : S i) (hA : ¬ A i) :
    (pend S A : Cells K) =
      pend S (NSet.union A (NSet.single i)) • single i Cell.fresh := by
  funext j
  rw [DiscreteFun.op_apply, pend_apply, pend_apply]
  by_cases hj : j = i
  · subst hj
    simp only [discreteFunSingleton_self]
    rw [ite_eq_left ⟨hS, hA⟩, ite_eq_right (fun h => h.2 (Or.inr rfl)), unit_left_id]
  · simp only [discreteFunSingleton_of_ne _ (Ne.symm hj)]
    rw [unit_right_id]
    congr 1
    exact propext (and_congr_right fun _ => not_congr ⟨Or.inl, fun h => h.resolve_right hj⟩)

end Cells

end NoStepIndex

end
