import Iris.Algebra.GenMap
import NoStepIndex.Model.Logic.BI

/-! # Ownership, components, updates and soundness

The laws of `Pred.ownM` (the index-free analogues of those of `UPred.ownM` in
`Iris/Instances/UPred/Instance.lean`), the basic update of ownership, ownership through a
component and under a name, and soundness (`pure_soundness`, `bupd_soundness`, `consistency`).

Updates are stated for the validity without an index, as the basic update of `Pred M` is:
`UpdV x P` says that every frame that is valid with `x` is valid with some `y` in `P`. An update
is a basic update of ownership for any algebra, with no discreteness (`bupd_ownM_updV`). A
frame-preserving update `x ~~> y` of Iris-Lean (`Iris/Algebra/Updates.lean`) preserves `✓` at
every index, hence `✓` itself, so it is one (`UpdV.of_update`, `bupd_ownM_update`).

**Components.** A library does not choose the algebra of the world. It asks that its own algebra
`A` be a component of an algebra `B` of the world (`Component A B`): an injection of `A` into `B`
that preserves composition and the unit, preserves and reflects validity, reflects the order, and
preserves updates and the elements that are their own core. An algebra is a component of itself
(`Component.refl`) and of a product that has it on either side (`Component.left`,
`Component.right`), and a component of a component is one (`Component.comp`).

`ownOf c a` owns the element `a` of a component `c` of the world: it owns the image of `a`. Its
laws are proved once, for every component (`ownOf_op`, `ownOf_valid`, `ownOf_updV`,
`ownOf_update`, `ownOf_unit`, `ownOf_persistent`). The image of an element owns it and the unit
owns only what is below the unit (`ownOf_holds_inj`, `ord_unit_of_ownOf_holds`).

**Names.** Ghost state with names is a finite map from ghost names (`GName`) to elements of an
algebra (Iris-Lean's `GenMap`). A frame is a finite map, so it leaves a name free: the unit
updates to a singleton at a fresh name (`GenMap.alloc_updV`), with no authority over the free
names, and an update of the element of a name is an update of the map (`GenMap.singleton_updV`).
`ownNamed c γ a` owns the element `a` under the name `γ` in a component `c` of finite maps: the
singleton of `γ` and `a` in `c`. A singleton is not a component (the unit is no singleton), so
its laws are its own, proved once: composition, validity, update, and allocation of a fresh name
for any valid element (`ownNamed_alloc`), which may depend on the name.

The tower's ownerships (`Model/Ghost/`) and the flat model's (`Model/Inv/Flat.lean`) are `ownOf`
at a component of their world. -/

namespace NoStepIndex
open Iris Iris.BI ORA

universe w u v

variable {M : Type _} [UORA M]

/-- Every frame that is valid with `x` is valid with some `y` in `P`. -/
def UpdV (x : M) (P : M → Prop) : Prop := ∀ z, ✓ (x • z) → ∃ y, P y ∧ ✓ (y • z)

/-- A frame-preserving update is one. -/
theorem UpdV.of_update {x y : M} (h : x ~~> y) : UpdV x (· = y) :=
  fun z hz => ⟨y, rfl, valid_iff_validN.mpr fun n => Update.total.mp h n z hz.validN⟩

namespace Pred

/-! ## Ownership -/

/-- Ownership of a composition is the separating conjunction of the ownerships. -/
theorem ownM_op (a b : M) : ownM (a • b) ⊣⊢ ownM a ∗ ownM b := by
  constructor
  · intro x ⟨hx, h⟩
    have hab : ✓ (a • b) := valid_of_ord h hx
    exact ⟨hx, a, b, h, ⟨valid_op_left hab, ord_refl a⟩, ⟨valid_op_right a b hab, ord_refl b⟩⟩
  · intro x ⟨hx, x1, x2, h, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hx, ord_trans (op_mono_ord h1 h2) h⟩

/-- Owned resources are valid. -/
theorem ownM_valid (a : M) : ownM a ⊢ ⌜✓ a⌝ := fun _ ⟨hx, h⟩ => ⟨valid_of_ord h hx, hx⟩

/-- Invalid resources cannot be owned. -/
theorem ownM_invalid (a : M) (h : ¬ ✓ a) : ownM a ⊢ False :=
  fun x hx => ⟨h ((ownM_valid a x hx).1), hx.1⟩

/-- Ownership of the unit is `emp`. -/
theorem ownM_unit_emp : ownM unit ⊣⊢@{Pred M} emp := .rfl

/-- The core of an owned resource is owned persistently. -/
theorem persistently_ownM_core (a : M) : ownM a ⊢ <pers> ownM (core a) :=
  fun _ ⟨hx, h⟩ => ⟨hx, valid_core hx, core_mono_ord h⟩

/-- Ownership of a resource that is its own core is persistent. -/
instance ownM_persistent (a : M) [CoreId a] : Persistent (ownM a) where
  persistent x h := by
    have h' := persistently_ownM_core a x h
    rwa [core_eqv_self] at h'

/-! ## Updates -/

/-- An update is a basic update of ownership. -/
theorem bupd_ownM_updV {x : M} {P : M → Prop} (h : UpdV x P) :
    ownM x ⊢ |==> ∃ y, ⌜P y⌝ ∧ ownM y := by
  intro w ⟨hw, hxw⟩
  refine ⟨hw, fun f hf => ?_⟩
  obtain ⟨y, hP, hy⟩ := h f (valid_of_ord (op_mono_left_ord f hxw) hf)
  have hy' : ✓ y := valid_op_left hy
  exact ⟨y, hy, exists_holds.2 ⟨y, ⟨hP, hy'⟩, hy', ord_refl y⟩⟩

/-- A frame-preserving update is a basic update of ownership. -/
theorem bupd_ownM_update {x y : M} (hup : x ~~> y) : ownM x ⊢ |==> ownM y := by
  intro w ⟨hw, hxw⟩
  refine ⟨hw, fun f hf => ?_⟩
  have hxf : ✓ (x • f) := valid_of_ord (op_mono_left_ord f hxw) hf
  have hyf : ✓ (y • f) := valid_iff_validN.mpr fun n => Update.total.mp hup n f hxf.validN
  exact ⟨y, hyf, valid_op_left hyf, ord_refl y⟩

end Pred

open Pred

/-! ## Components -/

/-- `A` is a component of `B`. -/
class Component (A : Type w) (B : Type v) [UCMRA A] [UCMRA B] where
  /-- The injection of the component. -/
  inj : A → B
  /-- The injection preserves composition. -/
  inj_op (a b : A) : inj (a • b) = inj a • inj b
  /-- The injection preserves the unit. -/
  inj_unit : inj (unit : A) = unit
  /-- The injection preserves and reflects validity. -/
  valid_inj_iff {a : A} : ✓ inj a ↔ ✓ a
  /-- The injection reflects the order. -/
  ord_of_inj_ord {a b : A} : inj a ≼ₒ inj b → a ≼ₒ b
  /-- The injection preserves updates. -/
  inj_updV {a : A} {P : A → Prop} : UpdV a P → UpdV (inj a) fun y => ∃ b, y = inj b ∧ P b
  /-- The injection preserves the elements that are their own core. -/
  coreId_inj (a : A) [CoreId a] : CoreId (inj a)

namespace Component

variable {A : Type w} {B B₁ B₂ : Type v} [UCMRA A] [UCMRA B] [UCMRA B₁] [UCMRA B₂]

/-- An algebra is a component of itself. -/
instance refl : Component A A where
  inj a := a
  inj_op _ _ := rfl
  inj_unit := rfl
  valid_inj_iff := .rfl
  ord_of_inj_ord h := h
  inj_updV h := fun z hz => let ⟨y, hy, hv⟩ := h z hz; ⟨y, ⟨y, rfl, hy⟩, hv⟩
  coreId_inj _ h := h

/-- A component of the left factor is a component of the product. -/
instance left [Component A B₁] : Component A (B₁ × B₂) where
  inj a := (inj a, unit)
  inj_op a b := Prod.ext (inj_op a b) unit_left_id.symm
  inj_unit := Prod.ext inj_unit rfl
  valid_inj_iff := ⟨fun h => valid_inj_iff.1 h.1, fun h => ⟨valid_inj_iff.2 h, unit_valid⟩⟩
  ord_of_inj_ord h := ord_of_inj_ord h.1
  inj_updV h := fun z hz =>
    let ⟨y, ⟨b, e, hb⟩, hv⟩ := inj_updV h z.1 hz.1
    ⟨(y, unit), ⟨b, by rw [e], hb⟩, hv, hz.2⟩
  coreId_inj a _ := haveI := coreId_inj (B := B₁) a; inferInstance

/-- A component of the right factor is a component of the product. -/
instance right [Component A B₂] : Component A (B₁ × B₂) where
  inj a := (unit, inj a)
  inj_op a b := Prod.ext unit_left_id.symm (inj_op a b)
  inj_unit := Prod.ext rfl inj_unit
  valid_inj_iff := ⟨fun h => valid_inj_iff.1 h.2, fun h => ⟨unit_valid, valid_inj_iff.2 h⟩⟩
  ord_of_inj_ord h := ord_of_inj_ord h.2
  inj_updV h := fun z hz =>
    let ⟨y, ⟨b, e, hb⟩, hv⟩ := inj_updV h z.2 hz.2
    ⟨(unit, y), ⟨b, by rw [e], hb⟩, hz.1, hv⟩
  coreId_inj a _ := haveI := coreId_inj (B := B₂) a; inferInstance

/-- A component of a component is a component. -/
@[instance_reducible] def comp {C : Type u} [UCMRA C] (d : Component B C) (c : Component A B) :
    Component A C where
  inj a := d.inj (c.inj a)
  inj_op a b := by rw [c.inj_op, d.inj_op]
  inj_unit := by rw [c.inj_unit, d.inj_unit]
  valid_inj_iff := d.valid_inj_iff.trans c.valid_inj_iff
  ord_of_inj_ord h := c.ord_of_inj_ord (d.ord_of_inj_ord h)
  inj_updV h := fun z hz =>
    let ⟨_, ⟨_, e, a', e', hP⟩, hv⟩ := d.inj_updV (c.inj_updV h) z hz
    ⟨_, ⟨a', by rw [e, e'], hP⟩, hv⟩
  coreId_inj a _ := haveI := c.coreId_inj a; d.coreId_inj _

end Component

/-! ## Ownership in a component -/

section
variable {M : Type v} [UCMRA M] {A : Type w} [UCMRA A] {c : Component A M} {a a' b : A}

/-- Ownership of the element `a` of the component `c`: ownership of its image. -/
def ownOf (c : Component A M) (a : A) : Pred M := ownM (c.inj a)

theorem ownOf_op : ownOf c (a • a') ⊣⊢ ownOf c a ∗ ownOf c a' := by
  unfold ownOf
  rw [c.inj_op]
  exact ownM_op _ _

theorem ownOf_valid : ownOf c a ⊢ ⌜✓ a⌝ :=
  (ownM_valid _).trans (pure_mono c.valid_inj_iff.1)

/-- An update of a component. -/
theorem ownOf_updV {P : A → Prop} (h : UpdV a P) :
    ownOf c a ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownOf c a' := by
  refine (bupd_ownM_updV (c.inj_updV h)).trans (BIUpdate.mono ?_)
  refine exists_elim fun _ => pure_elim_left fun ⟨a', e, hP⟩ => ?_
  subst e
  exact exists_intro_trans a' (and_intro (pure_intro hP) .rfl)

/-- An update to one element. -/
theorem ownOf_updV_eq (h : UpdV a (· = a')) : ownOf c a ⊢ |==> ownOf c a' :=
  (ownOf_updV h).trans (BIUpdate.mono (exists_elim fun _ => pure_elim_left fun e => e ▸ .rfl))

/-- A frame-preserving update. -/
theorem ownOf_update (h : a ~~> a') : ownOf c a ⊢ |==> ownOf c a' :=
  ownOf_updV_eq (UpdV.of_update h)

instance ownOf_persistent [CoreId a] : Persistent (ownOf c a) :=
  haveI := c.coreId_inj a
  ownM_persistent _

/-- Ownership of the unit is `emp`. -/
theorem ownOf_unit : ownOf c (unit : A) ⊣⊢ emp := by
  unfold ownOf
  rw [c.inj_unit]
  exact ownM_unit_emp

/-- The image of a valid element owns it. -/
theorem ownOf_holds_inj (ha : ✓ a) : (ownOf c a).holds (c.inj a) :=
  ownM_holds.2 ⟨c.valid_inj_iff.2 ha, ord_refl _⟩

/-- The image of `b` owns only what is below `b`. -/
theorem ord_of_ownOf_holds (h : (ownOf c a).holds (c.inj b)) : a ≼ₒ b :=
  c.ord_of_inj_ord (ownM_holds.1 h).2

/-- The unit owns only what is below the unit. -/
theorem ord_unit_of_ownOf_holds (h : (ownOf c a).holds unit) : a ≼ₒ unit :=
  ord_of_ownOf_holds (c.inj_unit ▸ h)

end

/-! ## Finite maps of names -/

/-- Ghost names. -/
abbrev GName := Nat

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

/-! ## Soundness -/

namespace Pred

/-- A proposition is valid (holds under no hypotheses) iff it holds at the unit. -/
theorem emp_entails_iff {P : Pred M} : (⊢ P) ↔ P.holds unit :=
  ⟨fun h => h unit ⟨unit_valid, ord_refl _⟩, fun h _ ⟨hx, hu⟩ => P.mono h hu hx⟩

/-- A valid basic update holds somewhere. -/
theorem exists_holds_of_bupd {P : Pred M} (h : ⊢ |==> P) : ∃ x, P.holds x := by
  obtain ⟨_, hP⟩ := emp_entails_iff.1 h
  obtain ⟨x, _, hx⟩ := hP unit (by rw [unit_left_id]; exact unit_valid)
  exact ⟨x, hx⟩

/-- Soundness of the pure embedding. -/
theorem pure_soundness {φ : Prop} : (⊢ (⌜φ⌝ : Pred M)) → φ :=
  fun h => (emp_entails_iff.1 h).1

/-- Soundness of the basic update. -/
theorem bupd_soundness {φ : Prop} : (⊢ (|==> ⌜φ⌝ : Pred M)) → φ :=
  fun h => (exists_holds_of_bupd h).elim fun _ hx => hx.1

/-- The logic is consistent. -/
theorem consistency : ¬ (⊢ (False : Pred M)) := pure_soundness

end Pred

end NoStepIndex
