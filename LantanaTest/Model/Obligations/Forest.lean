/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Obligations.Forest

/-! # Tests of the forest of obligations

Thread `0` with a child `0` (fuel `5`), which has a child `1` (fuel `7`): the forest invariant,
built by two allocations; the children, the subtree and the obligations owned by a thread; and a
thread outside the pool owning nothing. See `Lantana/Model/Obligations/Forest.lean`. -/

@[expose] public section

namespace LantanaTest.Model.Obligations.Forest

open Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model

/-- The obligations. -/
def Ω₀ : Obligations := insert (insert ∅ 0 (.assigned 5 0)) 1 (.assigned 7 0)

/-- Their parents. -/
def par₀ : OblMap Parent := insert (insert ∅ 0 (.thread 0)) 1 (.obl 0)

example : ForestWf Ω₀ 1 par₀ := by
  have h₀ : ForestWf (insert ∅ 0 (.assigned 5 0)) 1 (insert ∅ 0 (.thread 0)) :=
    (ForestWf.empty 1).alloc_obl (get?_empty 0) rfl (by decide)
  refine h₀.alloc_obl (p := .obl 0) (get?_insert_ne (by decide)) (show _ ∧ _ from ⟨?_, ?_⟩)
    (by decide)
  · exact Obligations.ownerOf_eq (get?_insert_eq rfl)
  · rw [Obligations.fuelOf_eq (get?_insert_eq rfl)]
    exact ofNat_lt_ofNat_iff.mpr (by decide)

example : (1 : OblId) ∈ Forest.kids par₀ (.obl 0) := by
  simp [par₀, get?_insert_eq]

example : (1 : OblId) ∈ Forest.subtree par₀ 0 :=
  Forest.subtree_closed (get?_insert_eq rfl) (Forest.subtree_root _ _)

/-- Thread `0` owns the obligation `0`. -/
example : (0 : OblId) ∈ Forest.owned Ω₀ par₀ 0 := by
  rw [Forest.mem_owned]
  refine ⟨?_, ?_⟩
  · simp [par₀, get?_insert_ne, get?_insert_eq]
  · simp [Ω₀, Obligations.ownerOf, get?_insert_ne, get?_insert_eq]

/-- A thread outside the pool owns nothing. -/
example (wf : ForestWf Ω₀ 1 par₀) : Forest.owned Ω₀ par₀ 1 = ∅ :=
  wf.owned_of_le (Nat.le_refl 1)

end LantanaTest.Model.Obligations.Forest

end
