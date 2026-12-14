import Iris.Algebra.GenMap
import NoStepIndex.Model.Ghost.Base
import NoStepIndex.Model.Ghost.In

/-! # Ghost state with names

Ghost state with names is a finite map from ghost names (`GName`) to elements of an algebra
(Iris-Lean's `GenMap`). A frame is a finite map, so it leaves a name free: the unit updates to a
singleton at a fresh name (`GenMap.alloc_updV`), with no authority over the free names, and an
update of the element of a name is an update of the map (`GenMap.singleton_updV`).

`ownNamed c γ a` owns the element `a` under the name `γ` in a component `c` of finite maps of the
world: the singleton of `γ` and `a` in `c`. A singleton is not a component (the unit is no
singleton), so its laws are its own, proved once: composition, validity, update, and allocation
of a fresh name for any valid element (`ownNamed_alloc`), which may depend on the name.

* At a rank: `GNamed F` is the constructor of finite maps from names to `F`, a component of the
  ghost state (`Model/Ghost/In.lean`). `own r γ a` owns the element `a` of `F` under the name
  `γ`, at rank `r`.
* In the base: `BNamed A` is the algebra of finite maps from names to `A`, a component of the
  base (`Model/Ghost/Base.lean`). `ownBaseNamed γ a` owns `a` under the name `γ`, and it fits at
  every rank. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe w u v

/-- Ghost names. -/
abbrev GName := Nat

/-! ## Finite maps of names -/

section GenMap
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

/-- Allocation: every frame leaves a name free, for an element that may depend on the name. -/
theorem GenMap.alloc_updV {f : Nat → β} (hf : ∀ γ, ✓ f γ) :
    UpdV (unit : GenMap β) fun m => ∃ γ, m = GenMap.singleton γ (f γ) := by
  intro z hz
  have hz' : ✓ z := by rwa [unit_left_id] at hz
  obtain ⟨γ, hγ⟩ := z.exists_fresh
  refine ⟨GenMap.singleton γ (f γ), ⟨γ, rfl⟩, ?_⟩
  rw [GenMap.op_singleton_comm _ _ hγ]
  intro k
  show ✓ (Iris.alter z.car γ (some (f γ)) k)
  unfold Iris.alter
  split
  · exact hf γ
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

end GenMap

/-! ## Ownership under a name -/

section
variable {M : Type v} [UCMRA M] {A : Type w} [CMRA A] {c : Component (GenMap A) M}
  {γ : GName} {a a' : A}

/-- Ownership of the element `a` under the ghost name `γ`, in the component `c` of finite maps of
names. -/
abbrev ownNamed (c : Component (GenMap A) M) (γ : GName) (a : A) : Pred M :=
  ownOf c (GenMap.singleton γ a)

theorem ownNamed_op : ownNamed c γ (a • a') ⊣⊢ ownNamed c γ a ∗ ownNamed c γ a' := by
  unfold ownNamed
  rw [← GenMap.singleton_map_op]
  exact ownOf_op

theorem ownNamed_valid : ownNamed c γ a ⊢ ⌜✓ a⌝ :=
  ownOf_valid.trans (pure_mono GenMap.singleton_valid_iff.1)

/-- A fresh name for any valid element, which may depend on the name. -/
theorem ownNamed_alloc {f : GName → A} (hf : ∀ γ, ✓ f γ) : ⊢ |==> ∃ γ, ownNamed c γ (f γ) := by
  refine (ownOf_unit (c := c)).2.trans <|
    (ownOf_updV (GenMap.alloc_updV hf)).trans (BIUpdate.mono ?_)
  refine exists_elim fun _ => pure_elim_left fun ⟨γ, e⟩ => ?_
  subst e
  exact exists_intro_trans γ .rfl

/-- An update of the element of a name. -/
theorem ownNamed_update (h : a ~~> a') : ownNamed c γ a ⊢ |==> ownNamed c γ a' :=
  ownOf_updV_eq (GenMap.singleton_updV h)

end

/-! ## Names at a rank -/

/-- Ghost state with names: finite maps from names to elements of `F`. -/
abbrev GNamed (F : Type w → Type w) (X : Type w) : Type w := GenMap (F X)

section GNamed
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {F : Type (max u v) → Type (max u v)} [∀ X, CMRA (F X)]
  [GhostIn (GNamed F) GF]

/-- Ownership of the element `a` of `F` under the ghost name `γ`, at rank `r`. -/
abbrev own (r : I) (γ : GName) (a : F (Carrier B GF r)) : IProp I B GF :=
  ownIn (F := GNamed F) r (GenMap.singleton γ a)

variable {r s t : I} {γ : GName} {a : F (Carrier B GF r)}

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

end GNamed

/-! ## Names in the base -/

/-- First-order ghost state with names: finite maps from names to elements of `A`. -/
abbrev BNamed (A : Type w) : Type w := GenMap A

section BNamed
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {A : Type w} [CMRA A] [Component (BNamed A) B]

/-- Ownership of the element `a` of `A` under the ghost name `γ`, in the base. -/
abbrev ownBaseNamed (γ : GName) (a : A) : IProp I B GF :=
  ownBaseIn (A := BNamed A) (GenMap.singleton γ a)

/-- Named first-order ghost state fits at every rank. -/
theorem fits_ownBaseNamed (r : I) (γ : GName) (a : A) :
    Fits r (ownBaseNamed γ a : IProp I B GF) :=
  fits_ownBaseIn (A := BNamed A) r _

/-- Named first-order ghost state is observed at the least rank. -/
instance HasRank.ownBaseNamed (γ : GName) (a : A) :
    HasRank (ownBaseNamed γ a : IProp I B GF) Rank.zero :=
  HasRank.ownBaseIn (A := BNamed A) _

end BNamed

end NoStepIndex

end
