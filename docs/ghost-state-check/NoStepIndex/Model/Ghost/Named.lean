import Iris.Algebra.GenMap
import NoStepIndex.Model.Ghost.In

/-! # Ghost state with names

`GNamed F` is the constructor of finite maps from ghost names to elements of `F` (Iris-Lean's
`GenMap`). `own r γ a` owns the element `a` of `F` under the name `γ`, at rank `r`. A fresh name
is allocated for any valid element (`own_alloc`): a frame is a finite map, so it leaves a name
free. No authority over the free names is needed. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe w u v

/-- Ghost state with names: finite maps from names to elements of `F`. -/
abbrev GNamed (F : Type w → Type w) (X : Type w) : Type w := GenMap (F X)

/-- Ghost names. -/
abbrev GName := Nat

section Alloc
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
    show some _ = some _
    refine congrArg some (GenMap.ext (funext fun k => ?_))
    by_cases hk : k = γ
    · subst hk
      show core ((GenMap.singleton k a).car k) = (GenMap.singleton k a).car k
      rw [GenMap.singleton_map_in]
      exact core_eqv_self (some a)
    · show core ((GenMap.singleton γ a).car k) = (GenMap.singleton γ a).car k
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
  show ✓ (Iris.alter z.car γ (some a) k)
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
    show ✓ ((GenMap.singleton k a').car k • z.car k)
    rw [GenMap.singleton_map_in]
    exact hv
  · have hk' : ✓ ((GenMap.singleton γ a).car k • z.car k) := hk
    show ✓ ((GenMap.singleton γ a').car k • z.car k)
    rw [GenMap.singleton_map_none e] at hk' ⊢
    exact hk'

end Alloc

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {F : Type (max u v) → Type (max u v)} [∀ X, CMRA (F X)]
  [GhostIn (GNamed F) GF]

/-- Ownership of the element `a` of `F` under the ghost name `γ`, at rank `r`. -/
def own (r : I) (γ : GName) (a : F (Carrier B GF r)) : IProp I B GF :=
  ownIn (F := GNamed F) r (GenMap.singleton γ a)

variable {r s t : I} {γ : GName} {a a' : F (Carrier B GF r)}

theorem own_op : (own r γ (a • a') : IProp I B GF) ⊣⊢ own r γ a ∗ own r γ a' := by
  unfold own
  rw [← GenMap.singleton_map_op]
  exact ownIn_op

theorem own_valid : (own r γ a : IProp I B GF) ⊢ ⌜✓ a⌝ :=
  ownIn_valid.trans (pure_mono GenMap.singleton_valid_iff.1)

/-- A fresh name for any valid element. -/
theorem own_alloc (ha : ✓ a) : ⊢ (|==> ∃ γ, own r γ a : IProp I B GF) := by
  refine (ownIn_unit (F := GNamed F) r).trans ?_
  refine (ownIn_updV (GenMap.alloc_updV ha)).trans (BIUpdate.mono ?_)
  refine exists_elim fun m => pure_elim_left fun ⟨γ, e⟩ => ?_
  subst e
  exact exists_intro_trans γ .rfl

/-- An update of the element of a name. -/
theorem own_update (h : a ~~> a') : (own r γ a : IProp I B GF) ⊢ |==> own r γ a' :=
  ownIn_updV_eq (F := GNamed F) (GenMap.singleton_updV h)

instance own_persistent [CoreId a] : Persistent (own r γ a : IProp I B GF) :=
  inferInstanceAs (Persistent (ownIn (F := GNamed F) r (GenMap.singleton γ a)))

/-- Named ghost state of rank `s` fits at every rank above `s`. -/
theorem fits_own (hs : s < r) (γ : GName) (a : F (Carrier B GF s)) :
    Fits r (own s γ a : IProp I B GF) :=
  fits_ownIn hs _

/-- Named ghost state of rank `r` does not fit at `r`. -/
theorem not_fits_own (ha : ✓ a) : ¬Fits r (own r γ a : IProp I B GF) :=
  not_fits_ownIn (F := GNamed F) (GenMap.singleton_valid_iff.2 ha)
    (GenMap.not_singleton_ord_unit γ a)

/-- Named ghost state of rank `s` is observed first at its successor. -/
instance HasRank.own (s : I) (γ : GName) (a : F (Carrier B GF s))
    [e : RankEq (Rank.succ s) t] : HasRank (own s γ a : IProp I B GF) t :=
  HasRank.ownIn (F := GNamed F) s _

end

end NoStepIndex

end
