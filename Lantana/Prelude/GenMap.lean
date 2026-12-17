/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import Iris.Algebra.Functions
public import Iris.Algebra.GenMap

/-! # Finite maps of a camera

Facts on Iris-Lean's `GenMap` that it does not state: discreteness, the validity and core of a
singleton map, and the updates of a singleton, by allocation at a fresh name and by a unit. They
are the laws behind the ghost resources of `Lantana.Ghost`.
-/

@[expose] public section

namespace Iris.GenMap

open ORA

variable {β : Type _}

instance instOFEDiscrete [OFE β] [OFE.Discrete β] : OFE.Discrete (GenMap β) where
  discrete_0 h := GenMap.ext (OFE.Discrete.discrete_0 (α := Nat → Option β) h)

instance instDiscrete [ORA β] [ORA.Discrete β] : ORA.Discrete (GenMap β) where
  discrete_valid h := ORA.discrete_valid (α := Nat → Option β) h
  discrete_ord h := ORA.discrete_ord (α := Nat → Option β) h

variable [ORA β]

theorem op_car_apply (x y : GenMap β) (k : Nat) : (x • y).car k = x.car k • y.car k := rfl

theorem singleton_validN_iff {n : SI} {γ : Nat} {y : β} : ✓{n} singleton γ y ↔ ✓{n} y := by
  refine ⟨fun h => ?_, fun h k => ?_⟩
  · have := h γ; rwa [singleton_map_in] at this
  · by_cases hk : k = γ
    · subst hk; rw [singleton_map_in]; exact h
    · rw [singleton_map_none hk]; trivial

theorem singleton_valid_iff {γ : Nat} {y : β} : ✓ singleton γ y ↔ ✓ y := by
  rw [valid_iff_validN, valid_iff_validN]
  exact forall_congr' fun _ => singleton_validN_iff

instance singleton_coreId {γ : Nat} {y : β} [CoreId y] : CoreId (singleton γ y) where
  core_id := congrArg some <| GenMap.ext <| funext fun k => by
    change core ((singleton γ y).car k) = (singleton γ y).car k
    by_cases hk : k = γ
    · subst hk; rw [singleton_map_in]; exact core_eqv_self (some y)
    · rw [singleton_map_none hk]; rfl

private theorem singleton_op_validN_iff {n : SI} {γ : Nat} {y : β} {m : GenMap β} :
    ✓{n} (singleton γ y • m) ↔ ✓{n} (some y • m.car γ) ∧ ∀ k, k ≠ γ → ✓{n} m.car k := by
  refine ⟨fun h => ⟨?_, fun k hk => ?_⟩, fun ⟨h1, h2⟩ k => ?_⟩
  · have := h γ; rwa [op_car_apply, singleton_map_in] at this
  · have := h k; rwa [op_car_apply, singleton_map_none hk, Option.op_none_left_id] at this
  · rw [op_car_apply]
    by_cases hk : k = γ
    · subst hk; rw [singleton_map_in]; exact h1
    · rw [singleton_map_none hk, Option.op_none_left_id]; exact h2 k hk

theorem singleton_updateP {γ : Nat} {y : β} {P : β → Prop} (h : y ~~>: P) :
    singleton γ y ~~>: fun m => ∃ y', m = singleton γ y' ∧ P y' := by
  refine UpdateP.total.mpr fun n m hm => ?_
  obtain ⟨hγ, hk⟩ := singleton_op_validN_iff.mp hm
  obtain ⟨y', hy', hv⟩ := h n (m.car γ) (by cases e : m.car γ <;> rw [e] at hγ <;> exact hγ)
  refine ⟨singleton γ y', ⟨y', rfl, hy'⟩, singleton_op_validN_iff.mpr ⟨?_, hk⟩⟩
  cases e : m.car γ <;> rw [e] at hv <;> exact hv

theorem alloc_updateP_strong_dep {f : Nat → β} {P : Nat → Prop}
    (HP : ∀ N, ∃ k, N ≤ k ∧ P k) (Hf : ∀ γ, P γ → ✓ f γ) :
    (UORA.unit : GenMap β) ~~>: fun m => ∃ γ, P γ ∧ m = singleton γ (f γ) := by
  refine UpdateP.total.mpr fun n m hm => ?_
  rw [unit_left_id] at hm
  obtain ⟨γ, hfree, hγ⟩ := m.exists_fresh_sat HP
  refine ⟨singleton γ (f γ), ⟨γ, hγ, rfl⟩, singleton_op_validN_iff.mpr ⟨?_, fun k _ => hm k⟩⟩
  rw [hfree]
  exact (Hf γ hγ).validN

theorem unit_update_singleton {γ : Nat} {ε : β} [hε : IsUnit ε] :
    (UORA.unit : GenMap β) ~~> singleton γ ε := by
  refine Update.total.mpr fun n m hm => ?_
  rw [unit_left_id] at hm
  refine singleton_op_validN_iff.mpr ⟨?_, fun k _ => hm k⟩
  have hmγ := hm γ
  cases e : m.car γ
  · exact hε.unit_valid.validN
  · rw [e] at hmγ
    change ✓{n} (ε • _)
    rw [hε.unit_left_id]
    exact hmγ

end Iris.GenMap
