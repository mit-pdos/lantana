/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Lantana.Prelude.Ids
public import Lantana.Algebra.ListOfSets
public import Lantana.BaseLogic.Ghost.Own

/-! # Big separating conjunctions over maps, sets and lists

Facts that Iris-Lean's `BigSepM` and `BigSepS` do not state: the witnesses of an existential under
a big separating conjunction over a finite map, chosen as one function (`bigSepM_skolem`); the
entries at two distinct keys taken out and put back changed (`bigSepM_insert_acc_2`); the part at
a set of keys (`bigSepM_restrict`); and, over sets of ids, insertion, erasure, union and wands
(`OblIds.bigSepS_insert`, `OblIds.bigSepS_erase`, `OblIds.bigSepS_union_2`,
`OblIds.bigSepS_wand_intro`); and the transfer of a big separating conjunction from `m₁` to a
pointwise related `m₂` (`MapForall2 R m₁ m₂`), as a round of the model does to its invariants
(`bigSepM_mapForall2`, `bigSepM_mapForall2_bupd`); and a range of thread indices re-indexed
from zero (`bigSepL_range'_sub`).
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

/-! ## Sets and maps of ids -/

section Ids

/-- `BigSepS.bigSepS_insert` for `Std.ExtTreeSet.insert`. -/
theorem OblIds.bigSepS_insert {PROP : Type _} [BI PROP] {Φ : OblId → PROP}
    {K : OblIds} {k : OblId} (hk : k ∉ K) :
    ([∗set] x ∈ K.insert k, Φ x) ⊣⊢ Φ k ∗ [∗set] x ∈ K, Φ x := by
  rw [OblIds.insert_eq_singleton_union]
  exact BigSepS.bigSepS_insert hk

/-- `BigSepS.bigSepS_delete` for `Std.ExtTreeSet.erase`. -/
theorem OblIds.bigSepS_erase {PROP : Type _} [BI PROP] {Φ : OblId → PROP}
    {K : OblIds} {k : OblId} (hk : k ∈ K) :
    ([∗set] x ∈ K, Φ x) ⊣⊢ Φ k ∗ [∗set] x ∈ K.erase k, Φ x := by
  rw [OblIds.erase_eq_diff]
  exact BigSepS.bigSepS_delete hk

/-- A wand from `X` to each member of a family over a set, from an entailment for each. -/
theorem OblIds.bigSepS_wand_intro {PROP : Type _} [BI PROP] {X : PROP}
    {Φ : OblId → PROP} {K : OblIds} (h : ∀ k, k ∈ K → X ⊢ Φ k) : ⊢ [∗set] k ∈ K, (X -∗ Φ k) :=
  BigSepS.bigSepS_intro fun hk => wand_intro (emp_sep.1.trans (h _ hk))

variable {PROP : Type _} [BI PROP] [BIAffine PROP]

open BigSepS LawfulSet in
/-- Two big separating conjunctions over sets combine into one over the union. -/
theorem OblIds.bigSepS_union_2 {Φ : OblId → PROP} {X Y : OblIds} :
    ([∗set] x ∈ X, Φ x) ∗ ([∗set] x ∈ Y, Φ x) ⊢ [∗set] x ∈ X ∪ Y, Φ x := by
  have hXY : X ∪ Y = X ∪ (Y \ X) := LawfulSet.ext fun x => by
    simp only [mem_union, mem_diff]; grind
  rw [hXY]
  exact (sep_mono_right (bigSepS_subseteq diff_subset_left)).trans
    (bigSepS_union disjoint_diff_right).2

/-- The part of a big separating conjunction over a map at the keys of `R`. -/
theorem bigSepM_restrict {V : Type _} (m : NatMap V) (R : NatSet)
    (hR : ∀ r, r ∈ R → (get? m r).isSome) {Φ : Nat → V → PROP} {Ψ : Nat → PROP}
    (h : ∀ k v, get? m k = some v → k ∈ R → Φ k v ⊢ Ψ k) :
    ([∗map] k ↦ v ∈ m, Φ k v) ⊢ [∗set] r ∈ R, Ψ r := by
  have heq : (FiniteMap.dom_set (PartialMap.filter (fun x (_ : V) => decide (x ∈ R)) m) :
      NatSet) = R := LawfulSet.ext fun x => by
    rw [LawfulFiniteMap.mem_dom_set, get?_filter]
    by_cases hx : x ∈ R
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hR x hx)
      simp [hv, hx]
    · cases get? m x <;> simp [hx]
  have hdom : ([∗set] x ∈ (FiniteMap.dom_set
      (PartialMap.filter (fun x (_ : V) => decide (x ∈ R)) m) : NatSet), Ψ x) ⊣⊢
      [∗map] x ↦ v ∈ m, if decide (x ∈ R) then Ψ x else emp := by
    refine BigSepM.bigSepM_dom.symm.trans ?_
    rw [BigSepM.bigSepM_filter_cond]
    exact .rfl
  rw [← heq]
  refine (BigSepM.bigSepM_mono fun {k v} hkv => ?_).trans hdom.mpr
  by_cases hk : k ∈ R
  · simp only [hk, decide_true, ite_true]
    exact h k v hkv hk
  · simp only [hk, decide_false]
    exact Affine.affine

end Ids

/-! ## Along a pointwise relation between maps -/

section MapForall2

variable {A B : Type _}

/-- Transfer a big separating conjunction along `MapForall2 R m₁ m₂`. -/
theorem bigSepM_mapForall2 {R : Nat → A → B → Prop} {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 R m₁ m₂) {Φ : Nat → A → PROP} {Ψ : Nat → B → PROP}
    (hΦΨ : ∀ k a b, R k a b → Φ k a ⊢ Ψ k b) :
    ([∗map] k ↦ a ∈ m₁, Φ k a) ⊢ [∗map] k ↦ b ∈ m₂, Ψ k b := by
  induction m₁ using LawfulFiniteMap.induction_on generalizing m₂ with
  | hemp =>
    rw [h.eq_empty]
    exact (BigSepM.bigSepM_empty.1.trans BigSepM.bigSepM_empty.2)
  | hins k a m₁ hk ih =>
    obtain ⟨b, hb, hR⟩ := h.insert_some
    refine (BigSepM.bigSepM_insert hk).1.trans ?_
    refine (sep_mono (hΦΨ k a b hR) (ih (h.delete_of_insert hk))).trans ?_
    exact (BigSepM.bigSepM_delete hb).2

/-- Transfer a big separating conjunction along `MapForall2 R m₁ m₂` under a basic update,
keeping a by-product for every entry of `m₁`. -/
theorem bigSepM_mapForall2_bupd [BIAffine PROP] [BIUpdate PROP] {R : Nat → A → B → Prop}
    {m₁ : NatMap A} {m₂ : NatMap B}
    (h : MapForall2 R m₁ m₂) {Φ Θ : Nat → A → PROP} {Ψ : Nat → B → PROP}
    (hΦΨ : ∀ k a b, R k a b → Φ k a ⊢ |==> (Ψ k b ∗ Θ k a)) :
    ([∗map] k ↦ a ∈ m₁, Φ k a) ⊢
      |==> (([∗map] k ↦ b ∈ m₂, Ψ k b) ∗ [∗map] k ↦ a ∈ m₁, Θ k a) := by
  induction m₁ using LawfulFiniteMap.induction_on generalizing m₂ with
  | hemp =>
    rw [h.eq_empty]
    iintro -
    imodintro
    isplitl []
    · iapply BigSepM.bigSepM_empty.2
      iempintro
    · iapply BigSepM.bigSepM_empty.2
      iempintro
  | hins k a m₁ hk ih =>
    obtain ⟨b, hb, hR⟩ := h.insert_some
    iintro H
    icases (BigSepM.bigSepM_insert hk).1 $$ H with ⟨Hk, HM⟩
    imod hΦΨ k a b hR $$ Hk with ⟨Hψ, Hθ⟩
    imod ih (h.delete_of_insert hk) $$ HM with ⟨HΨ, HΘ⟩
    imodintro
    isplitl [Hψ HΨ]
    · iapply (BigSepM.bigSepM_delete hb).2
      iframe
    · iapply (BigSepM.bigSepM_insert hk).2
      iframe

end MapForall2

/-! ## Over lists -/

/-- The forked threads `tc, …, tc + n - 1`, indexed from `0`. -/
theorem bigSepL_range'_sub {Ψ : Nat → PROP} (tc n : Nat) :
    ([∗list] j ∈ List.range' tc (tc + n - tc), Ψ j) ⊣⊢ [∗list] j ∈ List.range n, Ψ (tc + j) := by
  rw [Nat.add_sub_cancel_left, List.range'_eq_map_range, BigSepL.bigSepL_map]
  exact .rfl

/-- A big separating conjunction over a list of sets gives one over their union. -/
theorem bigSepL_bigSepS_unionList [BIAffine PROP] {S A : Type _} [LawfulFiniteSet S A]
    (L : List S) (Φ : A → PROP) :
    ([∗list] B ∈ L, [∗set] b ∈ B, Φ b) ⊢ [∗set] b ∈ unionList L, Φ b := by
  induction L with
  | nil =>
    rw [unionList_nil]
    iintro -
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  | cons B L ih =>
    rw [unionList_cons]
    iintro H
    icases BigSepL.bigSepL_cons.mp $$ H with ⟨HB, HL⟩
    ihave HL := ih $$ HL
    iapply BigSepS.bigSepS_union_elim $$ HB HL

end Lantana
