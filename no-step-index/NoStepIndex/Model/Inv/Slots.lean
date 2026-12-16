module

public import NoStepIndex.Model.Inv.Cell
public import NoStepIndex.Model.Inv.Registry

/-! # The slots of a registry

`Slots K`, a registry cell (`Model/Inv/Cell.lean`) for every name, a natural number, over the
labels `K`; the flat world owns it once (`Model/Inv/Flat.lean`), the tower at every rank
(`Model/InvTower/Registry.lean`). `enF E`, the enabled tokens of the names in `E`, and
`pendF S A`, the unregistered cells of the names of `S` outside `A`, have the laws that the
registry asks of its masks and domains. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris ORA
open ORA (core pcore unit)

universe u

/-- The slots of a registry: a cell for every name, a natural number. -/
abbrev Slots (K : Type u) : Type u := Nat → Cell K

namespace Slots

variable {K : Type u}

/-! ## One cell -/

section Single

/-- The slots whose only cell is `x`, at the name `i`. -/
def single (i : Nat) (x : Cell K) : Slots K := fun j => if j = i then x else unit

variable {i j : Nat} {x y : Cell K}

/-- The cell at its own name. -/
@[simp] theorem single_self (i : Nat) (x : Cell K) : single i x i = x := ite_eq_left rfl

theorem single_of_ne (h : j ≠ i) (x : Cell K) : single i x j = unit := ite_eq_right h

theorem single_op (i : Nat) (x y : Cell K) : single i x • single i y = single i (x • y) := by
  funext j
  change single i x j • single i y j = single i (x • y) j
  by_cases hj : j = i
  · subst hj; simp only [single_self]
  · rw [single_of_ne hj, single_of_ne hj, single_of_ne hj]; exact unit_left_id

theorem single_valid_iff : ✓ single i x ↔ ✓ x := by
  refine ⟨fun h => single_self i x ▸ h i, fun hx j => ?_⟩
  by_cases hj : j = i
  · subst hj; rw [single_self]; exact hx
  · rw [single_of_ne hj]; exact unit_valid

instance single_coreId (i : Nat) (x : Cell K) [CoreId x] : CoreId (single i x) where
  core_id := by
    rw [ORA.pcore_eq_core]
    refine congrArg some (funext fun j => ?_)
    change core (single i x j) = single i x j
    by_cases hj : j = i
    · subst hj; rw [single_self]; exact core_eqv_self x
    · rw [single_of_ne hj]; exact ORA.core_eqv_self _

theorem single_update (h : x ~~> y) : single i x ~~> single i y := by
  refine Update.total.mpr fun n z hz j => ?_
  have hj : ✓{n} (single i x j • z j) := hz j
  change ✓{n} (single i y j • z j)
  by_cases e : j = i
  · subst e
    rw [single_self] at hj ⊢
    exact Update.total.mp h n _ hj
  · rwa [single_of_ne e] at hj ⊢

end Single

/-! ## The enabled tokens and the unregistered cells -/

section Families

open Classical in
/-- The enabled tokens of the names in `E`. -/
def enF (E : NSet Nat) : Slots K := fun i => if E i then Cell.en else unit

open Classical in
/-- Every name of `S` outside `A` is unregistered. -/
def pendF (S A : NSet Nat) : Slots K := fun i => if S i ∧ ¬ A i then Cell.fresh else unit

variable {E₁ E₂ S T A A' : NSet Nat} {i : Nat}

open Classical in
theorem enF_apply (E : NSet Nat) (i : Nat) :
    (enF E : Slots K) i = if E i then Cell.en else unit := rfl

open Classical in
theorem pendF_apply (S A : NSet Nat) (i : Nat) :
    (pendF S A : Slots K) i = if S i ∧ ¬ A i then Cell.fresh else unit := rfl

theorem enF_union (h : NSet.Disjoint E₁ E₂) :
    (enF (NSet.union E₁ E₂) : Slots K) = enF E₁ • enF E₂ := by
  funext i
  change enF (NSet.union E₁ E₂) i = (enF E₁ i • enF E₂ i : Cell K)
  rw [enF_apply, enF_apply, enF_apply]
  by_cases h₁ : E₁ i <;> by_cases h₂ : E₂ i
  · exact (h _ h₁ h₂).elim
  all_goals simp [NSet.union, h₁, h₂, unit_left_id, unit_right_id]

theorem disjoint_of_valid_enF (hv : ✓ (enF E₁ • enF E₂ : Slots K)) : NSet.Disjoint E₁ E₂ :=
  fun k h₁ h₂ => by
    have : ✓ ((enF E₁ : Slots K) k • enF E₂ k) := hv k
    rw [enF_apply, enF_apply, ite_eq_left h₁, ite_eq_left h₂] at this
    exact Cell.not_valid_en_op_en this

theorem pendF_congr (h : ∀ k, S k → (A k ↔ A' k)) : (pendF S A : Slots K) = pendF S A' := by
  funext i
  rw [pendF_apply, pendF_apply]
  by_cases hS : S i
  · rw [h _ hS]
  · rw [ite_eq_right (fun h => hS h.1), ite_eq_right (fun h => hS h.1)]

theorem pendF_union (h : NSet.Disjoint S T) :
    (pendF (NSet.union S T) A : Slots K) = pendF S A • pendF T A := by
  funext i
  change pendF (NSet.union S T) A i = (pendF S A i • pendF T A i : Cell K)
  rw [pendF_apply, pendF_apply, pendF_apply]
  by_cases h₁ : S i <;> by_cases h₂ : T i
  · exact (h _ h₁ h₂).elim
  all_goals by_cases hA : A i <;> simp [NSet.union, h₁, h₂, hA, unit_left_id, unit_right_id]

theorem mem_of_valid_pendF_op_tag {c : K} (hS : S i)
    (hv : ✓ (pendF S A • single i (Cell.tag c))) : A i := by
  refine Classical.byContradiction fun hA => ?_
  have : ✓ ((pendF S A : Slots K) i • single i (Cell.tag c) i) := hv i
  rw [pendF_apply, single_self, ite_eq_left ⟨hS, hA⟩] at this
  exact Cell.not_valid_fresh_op_tag c this

theorem pendF_eq_op_single (hS : S i) (hA : ¬ A i) :
    (pendF S A : Slots K) = pendF S (NSet.union A (NSet.single i)) • single i Cell.fresh := by
  funext j
  change (pendF S A : Slots K) j = pendF S (NSet.union A (NSet.single i)) j •
    single i Cell.fresh j
  rw [pendF_apply, pendF_apply]
  by_cases hj : j = i
  · subst hj
    rw [single_self, ite_eq_left ⟨hS, hA⟩, ite_eq_right (fun h => h.2 (Or.inr rfl)),
      unit_left_id]
  · rw [single_of_ne hj, unit_right_id]
    congr 1
    exact propext (and_congr_right fun _ => not_congr ⟨Or.inl, fun h => h.resolve_right hj⟩)

end Families

end Slots

end NoStepIndex

end

end
