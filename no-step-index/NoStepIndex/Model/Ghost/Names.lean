module

public import Iris.Algebra.GenMap
public import NoStepIndex.Model.Ghost.Own

/-! # Ghost names

Ghost state with names is a finite map from names to elements of an algebra (Iris-Lean's
`GenMap`). This file has what both kinds of named ghost state need of finite maps, the first-order
kind in the base (`NoStepIndex/Model/Ghost/Base.lean`) and the higher-order kind at a rank
(`NoStepIndex/Model/Ghost/Named.lean`): a singleton is valid exactly when its element is
(`GenMap.singleton_valid_iff`), it is its own core when its element is
(`GenMap.singleton_coreId`), it is not below the unit (`GenMap.not_singleton_ord_unit`), an update
of its element is an update of it (`GenMap.singleton_updV`), and the unit updates to a singleton
at a fresh name (`GenMap.alloc_updV`): a frame is a finite map, so it leaves a name free. No
authority over the free names is needed. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris ORA
open ORA (core pcore unit)

/-- Ghost names. -/
abbrev GName := Nat

section
variable {β : Type _} [CMRA β]

example : UCMRA (GenMap β) := inferInstance

/-- A singleton is valid exactly when its element is. -/
theorem GenMap.singleton_valid_iff {γ : Nat} {a : β} : ✓ (GenMap.singleton γ a) ↔ ✓ a := by
  constructor
  · intro h
    have := h γ
    rwa [GenMap.singleton_map_in] at this
  · intro ha k
    by_cases hk : k = γ
    · subst hk; rw [GenMap.singleton_map_in]; exact ha
    · rw [GenMap.singleton_map_none hk]; trivial

/-- A singleton of an element that is its own core is its own core. -/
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

/-- A singleton is not below the unit. -/
theorem GenMap.not_singleton_ord_unit (γ : Nat) (a : β) :
    ¬(GenMap.singleton γ a : GenMap β) ≼ₒ unit := fun h => by
  have h' := h γ
  rw [GenMap.singleton_map_in] at h'
  exact Iris.Option.not_some_ord_none h'

/-- Allocation: every frame leaves a name free. -/
theorem GenMap.alloc_updV {a : β} (ha : ✓ a) :
    UpdV (unit : GenMap β) fun m => ∃ γ, m = GenMap.singleton γ a := by
  intro z hz
  have hz' : ✓ z := by rwa [unit_left_id] at hz
  obtain ⟨γ, hγ⟩ := z.exists_fresh
  refine ⟨GenMap.singleton γ a, ⟨γ, rfl⟩, ?_⟩
  rw [GenMap.op_singleton_comm _ a hγ]
  intro k
  change ✓ (Iris.alter z.car γ (some a) k)
  unfold Iris.alter
  split
  · exact ha
  · exact hz' k

/-- An update of the element of one name. -/
theorem GenMap.singleton_updV {γ : Nat} {a a' : β} (h : a ~~> a') :
    UpdV (GenMap.singleton γ a) (· = GenMap.singleton γ a') := by
  intro z hz
  refine ⟨_, rfl, fun k => ?_⟩
  have hk := hz k
  by_cases e : k = γ
  · subst e
    have hk' : ✓ ((GenMap.singleton k a).car k • z.car k) := hk
    rw [GenMap.singleton_map_in] at hk'
    obtain ⟨_, rfl, hv⟩ := UpdV.of_update (Update.option a a' h) (z.car k) hk'
    change ✓ ((GenMap.singleton k a').car k • z.car k)
    rw [GenMap.singleton_map_in]
    exact hv
  · have hk' : ✓ ((GenMap.singleton γ a).car k • z.car k) := hk
    change ✓ ((GenMap.singleton γ a').car k • z.car k)
    rw [GenMap.singleton_map_none e] at hk' ⊢
    exact hk'

end

end NoStepIndex

end

end
