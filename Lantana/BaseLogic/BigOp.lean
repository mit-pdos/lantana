/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI
public import Iris.ProofMode

/-! # Big separating conjunctions over maps: skolemisation and two-point access

Two facts that Iris-Lean's `BigSepM` does not state: the witnesses of an existential under a big
separating conjunction over a finite map, chosen as one function (`bigSepM_skolem`), and the
entries at two distinct keys taken out and put back changed (`bigSepM_insert_acc_2`).
-/

@[expose] public section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap

variable {PROP : Type _} [BI PROP] {K V : Type _} {M : Type _ → Type _} [LawfulFiniteMap M K]
  [DecidableEq K]

/-- The witnesses of an existential below a big separating conjunction over a finite map, as one
function; `a₀` is its value off the map. -/
theorem bigSepM_skolem {A : Type _} (a₀ : A) (m : M V) (Φ : K → V → A → PROP) :
    ([∗map] k ↦ x ∈ m, ∃ a, Φ k x a) ⊢ ∃ f : K → A, [∗map] k ↦ x ∈ m, Φ k x (f k) := by
  induction m using LawfulFiniteMap.induction_on with
  | hemp =>
    iintro H
    iexists fun _ => a₀
    iapply (BigSepM.bigSepM_empty (Φ := fun k x => Φ k x a₀)).2
    iapply (BigSepM.bigSepM_empty (Φ := fun k x => iprop(∃ a, Φ k x a))).1 $$ H
  | hins i x m hi ih =>
    iintro H
    icases (BigSepM.bigSepM_insert hi).1 $$ H with ⟨⟨%a, Ha⟩, H⟩
    icases ih $$ H with ⟨%f, H⟩
    iexists fun k => if k = i then a else f k
    iapply (BigSepM.bigSepM_insert hi).2
    simp only [ite_true]
    iframe Ha
    iapply BigSepM.bigSepM_mono ?_ $$ H
    intro k y hk
    have hki : k ≠ i := fun h => by rw [h, hi] at hk; cases hk
    simp only [hki, ite_false]
    exact .rfl

/-- The entries at two distinct keys out, and back changed. -/
theorem bigSepM_insert_acc_2 {Φ : K → V → PROP} {m : M V} {i j : K} {x y : V} (hij : i ≠ j)
    (hi : get? m i = some x) (hj : get? m j = some y) :
    ([∗map] k ↦ v ∈ m, Φ k v) ⊢ Φ i x ∗ Φ j y ∗
      ∀ x' y', Φ i x' -∗ Φ j y' -∗ [∗map] k ↦ v ∈ insert (insert m i x') j y', Φ k v := by
  have hj' : get? (delete m i) j = some y := by rw [get?_delete_ne hij]; exact hj
  have hfj : get? (delete (delete m i) j) j = none := get?_delete_eq rfl
  iintro Hm
  icases (BigSepM.bigSepM_delete hi).1 $$ Hm with ⟨Hx, Hm⟩
  icases (BigSepM.bigSepM_delete hj').1 $$ Hm with ⟨Hy, Hm⟩
  iframe Hx Hy
  iintro %x' %y' Hx Hy
  have hm : insert (insert m i x') j y' = insert (insert (delete (delete m i) j) j y') i x' := by
    apply equiv_iff_eq.mp
    intro k
    by_cases hkj : j = k
    · subst hkj
      rw [get?_insert_eq rfl, get?_insert_ne hij, get?_insert_eq rfl]
    · by_cases hki : i = k
      · subst hki
        rw [get?_insert_ne hkj, get?_insert_eq rfl, get?_insert_eq rfl]
      · rw [get?_insert_ne hkj, get?_insert_ne hki, get?_insert_ne hki, get?_insert_ne hkj,
          get?_delete_ne hkj, get?_delete_ne hki]
  have hfi : get? (insert (delete (delete m i) j) j y') i = none := by
    rw [get?_insert_ne (Ne.symm hij), get?_delete_ne (Ne.symm hij), get?_delete_eq rfl]
  rw [hm]
  iapply (BigSepM.bigSepM_insert hfi).2
  iframe Hx
  iapply (BigSepM.bigSepM_insert hfj).2
  iframe Hy Hm

end Lantana
