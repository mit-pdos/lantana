module

public import Iris.Algebra.GenMap
public import Iris.Algebra.HeapView
public import Iris.Algebra.Updates
public import Iris.BI
public import Iris.Std.Positives

/-! # Additions to Iris-Lean

Facts about Iris-Lean's types that Iris-Lean does not have, stated in its namespaces: every
positive is the image of a natural number (`Pos.ofNat_toNat_sub_one`), the validity, the core, the
order and the frame-preserving update of a singleton of the finite maps of ghost names
(`GenMap.singleton_valid_iff`, `GenMap.singleton_update`), the update of the unit to a singleton
of a unit (`GenMap.unit_update_singleton`), a nondeterministic update of a discrete algebra at a
singleton (`GenMap.singleton_updateP_valid`), the persistence of a discarded authority of a heap
view (`HeapView.auth_discard_coreId`), the order of an equality (`ORA.ord_of_eq`), a big separating
conjunction split by a filter (`BigSepL.bigSepL_filter_split`), and an existential introduced under
a basic update (`bupd_exists_intro_trans`). -/

@[expose] public section

/-- `Pos.ofNat`, which sends `n` to the positive `n + 1`, is onto. -/
theorem Pos.ofNat_toNat_sub_one (p : Pos) : Pos.ofNat (p.toNat - 1) = p :=
  Pos.Pos_toNat_inj (by rw [Pos.toNat_ofNat]; have := Pos.Pos_toNat_pos p; omega)

namespace Iris

theorem ORA.ord_of_eq {α : Type _} [ORA α] [OrderRefl α] {a b : α} (h : a = b) : a ≼ₒ b :=
  h ▸ ORA.ord_refl a

section GenMap
open ORA
variable {β : Type _} [ORA β]

theorem GenMap.singleton_valid_iff {γ : Nat} {a : β} : ✓ (GenMap.singleton γ a) ↔ ✓ a := by
  constructor
  · intro h
    have := h γ
    rwa [GenMap.singleton_map_in] at this
  · intro ha k
    by_cases hk : k = γ
    · subst hk; rw [GenMap.singleton_map_in]; exact ha
    · rw [GenMap.singleton_map_none hk]; trivial

instance GenMap.singleton_coreId (γ : Nat) (a : β) [CoreId a] :
    CoreId (GenMap.singleton γ a) where
  core_id := by
    change some _ = some _
    refine congrArg some (GenMap.ext (funext fun k => ?_))
    by_cases hk : k = γ
    · subst hk
      change core ((GenMap.singleton k a).car k) = (GenMap.singleton k a).car k
      rw [GenMap.singleton_map_in]
      exact core_eqv_self (some a)
    · change core ((GenMap.singleton γ a).car k) = (GenMap.singleton γ a).car k
      rw [GenMap.singleton_map_none hk]
      rfl

theorem GenMap.not_singleton_ord_unit (γ : Nat) (a : β) :
    ¬(GenMap.singleton γ a : GenMap β) ≼ₒ unit := fun h => by
  have h' := h γ
  rw [GenMap.singleton_map_in] at h'
  exact Option.not_some_ord_none h'

theorem GenMap.singleton_update {γ : Nat} {a a' : β} (h : a ~~> a') :
    GenMap.singleton γ a ~~> GenMap.singleton γ a' := by
  refine Update.total.mpr fun n z hz k => ?_
  have hk : ✓{n} ((GenMap.singleton γ a).car k • z.car k) := hz k
  change ✓{n} ((GenMap.singleton γ a').car k • z.car k)
  by_cases e : k = γ
  · subst e
    rw [GenMap.singleton_map_in] at hk ⊢
    exact Update.option a a' h n (some (z.car k)) hk
  · rwa [GenMap.singleton_map_none e] at hk ⊢

/-- The unit updates to a singleton of a unit, at any name. -/
theorem GenMap.unit_update_singleton {ε : β} [IsUnit ε] (γ : Nat) :
    (unit : GenMap β) ~~> GenMap.singleton γ ε := by
  refine Update.total.mpr fun n z hz k => ?_
  rw [unit_left_id] at hz
  change ✓{n} ((GenMap.singleton γ ε).car k • z.car k)
  by_cases e : k = γ
  · subst e
    rw [GenMap.singleton_map_in]
    cases h : z.car k with
    | none => exact (IsUnit.unit_valid (ε := ε)).validN
    | some b =>
      change ✓{n} some (ε • b)
      rw [IsUnit.unit_left_id]
      exact h ▸ hz k
  · rw [GenMap.singleton_map_none e]
    exact (unit_left_id (x := z.car k)).symm ▸ hz k

/-- A nondeterministic update of a discrete algebra, at a singleton, against every frame of the
validity that has no step index. -/
theorem GenMap.singleton_updateP_valid [Discrete β] {γ : Nat} {a : β} {P : β → Prop}
    (h : a ~~>: P) (z : GenMap β) (hz : ✓ (GenMap.singleton γ a • z)) :
    ∃ y, (∃ a', P a' ∧ y = GenMap.singleton γ a') ∧ ✓ (y • z) := by
  have hγ : ✓ ((GenMap.singleton γ a).car γ • z.car γ) := hz γ
  rw [GenMap.singleton_map_in] at hγ
  obtain ⟨a', ha', hv⟩ := UpdateP.discrete.mp h (z.car γ) (by
    cases e : z.car γ <;> rw [e] at hγ <;> exact hγ)
  refine ⟨GenMap.singleton γ a', ⟨a', ha', rfl⟩, fun k => ?_⟩
  change ✓ ((GenMap.singleton γ a').car k • z.car k)
  by_cases e : k = γ
  · subst e
    rw [GenMap.singleton_map_in]
    cases e' : z.car k <;> rw [e'] at hv <;> exact hv
  · have hk : ✓ ((GenMap.singleton γ a).car k • z.car k) := hz k
    rwa [GenMap.singleton_map_none e] at hk ⊢

end GenMap

/-- A discarded authority of a heap view is its own core. -/
instance HeapView.auth_discard_coreId {K V : Type _} {H : Type _ → Type _}
    [Std.LawfulPartialMap H K] [ORA V] {m : H V} :
    ORA.CoreId (HeapView.Auth .discard m : HeapView K V H) := by
  unfold HeapView.Auth; infer_instance

theorem bupd_exists_intro_trans {PROP : Type _} [BI PROP] [BIUpdate PROP] {α : Sort _} {P : PROP}
    {Ψ : α → PROP} (a : α) (h : P ⊢ Ψ a) : P ⊢ |==> ∃ a, Ψ a :=
  (BI.exists_intro_trans a h).trans bupd_intro

namespace BI.BigSepL

theorem bigSepL_filter_split {PROP : Type _} [BI PROP] {A : Type _} (Φ : A → PROP)
    (p : A → Bool) (l : List A) :
    ([∗list] x ∈ l, Φ x) ⊣⊢
      ([∗list] x ∈ l.filter p, Φ x) ∗ [∗list] x ∈ l.filter (fun x => !p x), Φ x :=
  (bigSepL_perm (List.filter_append_perm p l).symm).trans bigSepL_append

end BI.BigSepL

end Iris

end
