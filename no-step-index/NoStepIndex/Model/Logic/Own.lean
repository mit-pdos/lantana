module

public import Iris.Algebra.GenMap
public import Iris.Algebra.IsOp
public import Iris.ProofMode.Classes
public import NoStepIndex.Model.Logic.BI

/-! # Ownership, components and updates

The laws of `Pred.ownM`, the basic update of ownership, and ownership through a component and
under a name (`docs/two-foundations.md` §2, "Ownership"). Updates are stated for the validity
without an index (`UpdateV`): an update is a basic update of ownership in any algebra, with no
discreteness (`bupd_ownM_updateV`), and a frame-preserving update of Iris-Lean is one
(`UpdateV.of_update`), as is a nondeterministic one of a discrete algebra (`UpdateV.of_updateP`).
`ownOf c a` owns the image of `a` under the component `c`; its laws are proved once for every
component, among them that the ownership of a big operation over a finite map is that of its parts
(`ownOf_bigOpM`). Ghost names index a finite map (`GenMap`): a frame leaves infinitely many names
free, so the unit updates to a singleton at a fresh name that satisfies any infinite predicate
(`UpdateV.genMap_alloc`). A singleton is not a component (the unit is none),
so `ownNamed c γ a` has laws of its own, Iris-Lean's laws of `iOwn`: allocation at a fresh name
(`ownNamed_alloc_strong`, `ownNamed_alloc_cofinite`, `ownNamed_alloc`), the validity of two
elements owned at once (`ownNamed_valid_op`), updates (`ownNamed_update`, `ownNamed_update_op`
of two elements owned at once, and `ownNamed_updateP` for a discrete algebra), the unit at every
name (`ownNamed_unit`), and the ownership of a big operation over a finite map, which is that of
its parts (`ownNamed_bigOpM`, `bigSepM_ownNamed`). The proof mode splits and combines ownership
under a name as Iris-Lean's splits and combines `iOwn`, by Iris-Lean's `IsOp`: an introduction
pattern splits `ownNamed c γ (a • b)` (`intoSep_ownNamed`) or takes either part of it
(`intoAnd_ownNamed`), `isplit` and `icombine … as` make it
(`fromSep_ownNamed`, `combineSepAs_ownNamed`), and `icombine … gives` gives the validity of the
composition (`combineSepGives_ownNamed`), at every component, so in the base. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA

universe w u v v₁ v₂

variable {M : Type _} [UORA M]

/-- Every frame that is valid with `x` is valid with some `y` in `P`. -/
def UpdateV (x : M) (P : M → Prop) : Prop := ∀ z, ✓ (x • z) → ∃ y, P y ∧ ✓ (y • z)

theorem UpdateV.of_update {x y : M} (h : x ~~> y) : UpdateV x (· = y) :=
  fun z hz => ⟨y, rfl, valid_iff_validN.mpr fun n => Update.total.mp h n z hz.validN⟩

/-- A nondeterministic update of a discrete algebra is an update for the validity without an
index. -/
theorem UpdateV.of_updateP [Discrete M] {x : M} {P : M → Prop} (h : x ~~>: P) : UpdateV x P :=
  fun z hz => by
    obtain ⟨y, hy, hv⟩ := h 0 (some z) hz.validN
    exact ⟨y, hy, discrete_valid hv⟩

namespace Pred

/-! ## Ownership -/

theorem ownM_mono {a b : M} (h : b ≼ₒ a) : ownM a ⊢ ownM b :=
  fun _ ⟨hx, h'⟩ => ⟨hx, ord_trans h h'⟩

theorem ownM_op (a b : M) : ownM (a • b) ⊣⊢ ownM a ∗ ownM b := by
  constructor
  · intro x ⟨hx, h⟩
    have hab : ✓ (a • b) := valid_of_ord h hx
    exact ⟨hx, a, b, h, ⟨valid_op_left hab, ord_refl a⟩, ⟨valid_op_right a b hab, ord_refl b⟩⟩
  · intro x ⟨hx, x1, x2, h, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hx, ord_trans (op_mono_ord h1 h2) h⟩

theorem ownM_valid (a : M) : ownM a ⊢ ⌜✓ a⌝ := fun _ ⟨hx, h⟩ => ⟨valid_of_ord h hx, hx⟩

theorem ownM_invalid (a : M) (h : ¬ ✓ a) : ownM a ⊢ False :=
  fun x hx => ⟨h ((ownM_valid a x hx).1), hx.1⟩

theorem ownM_unit_emp : ownM unit ⊣⊢@{Pred M} emp := .rfl

theorem persistently_ownM_core (a : M) : ownM a ⊢ <pers> ownM (core a) :=
  fun _ ⟨hx, h⟩ => ⟨hx, valid_core hx, core_mono_ord h⟩

instance ownM_persistent (a : M) [CoreId a] : Persistent (ownM a) where
  persistent x h := by
    have h' := persistently_ownM_core a x h
    rwa [core_eqv_self] at h'

/-! ## Updates -/

theorem bupd_ownM_updateV {x : M} {P : M → Prop} (h : UpdateV x P) :
    ownM x ⊢ |==> ∃ y, ⌜P y⌝ ∧ ownM y := by
  intro w ⟨hw, hxw⟩
  refine ⟨hw, fun f hf => ?_⟩
  obtain ⟨y, hP, hy⟩ := h f (valid_of_ord (op_mono_left_ord f hxw) hf)
  have hy' : ✓ y := valid_op_left hy
  exact ⟨y, hy, exists_holds.2 ⟨y, ⟨hP, hy'⟩, hy', ord_refl y⟩⟩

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
  inj_updateV {a : A} {P : A → Prop} : UpdateV a P → UpdateV (inj a) fun y => ∃ b, y = inj b ∧ P b
  /-- The injection preserves the elements that are their own core. -/
  coreId_inj (a : A) [CoreId a] : CoreId (inj a)

attribute [instance] Component.coreId_inj

namespace Component

variable {A : Type w} {B : Type v} {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA A] [UCMRA B] [UCMRA B₁]
  [UCMRA B₂]

/-- An algebra is a component of itself. -/
instance refl : Component A A where
  inj a := a
  inj_op _ _ := rfl
  inj_unit := rfl
  valid_inj_iff := .rfl
  ord_of_inj_ord h := h
  inj_updateV h := fun z hz => let ⟨y, hy, hv⟩ := h z hz; ⟨y, ⟨y, rfl, hy⟩, hv⟩
  coreId_inj _ h := h

/-- A component of the left factor is a component of the product. -/
instance left [Component A B₁] : Component A (B₁ × B₂) where
  inj a := (inj a, unit)
  inj_op a b := Prod.ext (inj_op a b) unit_left_id.symm
  inj_unit := Prod.ext inj_unit rfl
  valid_inj_iff := ⟨fun h => valid_inj_iff.1 h.1, fun h => ⟨valid_inj_iff.2 h, unit_valid⟩⟩
  ord_of_inj_ord h := ord_of_inj_ord h.1
  inj_updateV h := fun z hz =>
    let ⟨y, ⟨b, e, hb⟩, hv⟩ := inj_updateV h z.1 hz.1
    ⟨(y, unit), ⟨b, by rw [e], hb⟩, hv, hz.2⟩
  coreId_inj _ _ := inferInstance

/-- A component of the right factor is a component of the product. -/
instance right [Component A B₂] : Component A (B₁ × B₂) where
  inj a := (unit, inj a)
  inj_op a b := Prod.ext unit_left_id.symm (inj_op a b)
  inj_unit := Prod.ext rfl inj_unit
  valid_inj_iff := ⟨fun h => valid_inj_iff.1 h.2, fun h => ⟨unit_valid, valid_inj_iff.2 h⟩⟩
  ord_of_inj_ord h := ord_of_inj_ord h.2
  inj_updateV h := fun z hz =>
    let ⟨y, ⟨b, e, hb⟩, hv⟩ := inj_updateV h z.2 hz.2
    ⟨(unit, y), ⟨b, by rw [e], hb⟩, hz.1, hv⟩
  coreId_inj _ _ := inferInstance

/-- A component of a component is a component. -/
@[instance_reducible] def comp {C : Type u} [UCMRA C] (d : Component B C) (c : Component A B) :
    Component A C where
  inj a := d.inj (c.inj a)
  inj_op a b := by rw [c.inj_op, d.inj_op]
  inj_unit := by rw [c.inj_unit, d.inj_unit]
  valid_inj_iff := d.valid_inj_iff.trans c.valid_inj_iff
  ord_of_inj_ord h := c.ord_of_inj_ord (d.ord_of_inj_ord h)
  inj_updateV h := fun z hz =>
    let ⟨_, ⟨_, e, a', e', hP⟩, hv⟩ := d.inj_updateV (c.inj_updateV h) z hz
    ⟨_, ⟨a', by rw [e, e'], hP⟩, hv⟩
  coreId_inj _ _ := inferInstance

theorem inj_ord_mono (c : Component A B) {a b : A} (h : a ≼ₒ b) : c.inj a ≼ₒ c.inj b :=
  let ⟨z, e⟩ := OrdInc.ord_inc h
  IncOrd.inc_ord ⟨c.inj z, by rw [e, c.inj_op]⟩

end Component

/-! ## Ownership in a component -/

section OwnOf
variable {M : Type v} [UCMRA M] {A : Type w} [UCMRA A] {c : Component A M} {a a' b : A}

/-- Ownership of the element `a` of the component `c`: ownership of its image. -/
def ownOf (c : Component A M) (a : A) : Pred M := ownM (c.inj a)

theorem ownOf_mono (h : b ≼ₒ a) : ownOf c a ⊢ ownOf c b := ownM_mono (c.inj_ord_mono h)

theorem ownOf_op : ownOf c (a • a') ⊣⊢ ownOf c a ∗ ownOf c a' := by
  unfold ownOf
  rw [c.inj_op]
  exact ownM_op _ _

theorem ownOf_valid : ownOf c a ⊢ ⌜✓ a⌝ :=
  (ownM_valid _).trans (pure_mono c.valid_inj_iff.1)

/-- Ownership in a component takes every update of the component. -/
theorem ownOf_updateV {P : A → Prop} (h : UpdateV a P) :
    ownOf c a ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownOf c a' := by
  refine (bupd_ownM_updateV (c.inj_updateV h)).trans (BIUpdate.mono ?_)
  refine exists_elim fun _ => pure_elim_left fun ⟨a', e, hP⟩ => ?_
  subst e
  exact exists_intro_trans a' (and_intro (pure_intro hP) .rfl)

theorem ownOf_updateV_eq (h : UpdateV a (· = a')) : ownOf c a ⊢ |==> ownOf c a' :=
  (ownOf_updateV h).trans (BIUpdate.mono (exists_elim fun _ => pure_elim_left fun e => e ▸ .rfl))

theorem ownOf_update (h : a ~~> a') : ownOf c a ⊢ |==> ownOf c a' :=
  ownOf_updateV_eq (UpdateV.of_update h)

/-- Ownership in a component takes every nondeterministic update of a discrete algebra. -/
theorem ownOf_updateP [Discrete A] {P : A → Prop} (h : a ~~>: P) :
    ownOf c a ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownOf c a' :=
  ownOf_updateV (UpdateV.of_updateP h)

instance ownOf_persistent [CoreId a] : Persistent (ownOf c a) := ownM_persistent _

theorem ownOf_unit : ownOf c (unit : A) ⊣⊢ emp := by
  unfold ownOf
  rw [c.inj_unit]
  exact ownM_unit_emp

theorem ownOf_holds_inj (ha : ✓ a) : (ownOf c a).holds (c.inj a) :=
  ownM_holds.2 ⟨c.valid_inj_iff.2 ha, ord_refl _⟩

theorem ord_of_ownOf_holds (h : (ownOf c a).holds (c.inj b)) : a ≼ₒ b :=
  c.ord_of_inj_ord (ownM_holds.1 h).2

theorem ord_unit_of_ownOf_holds (h : (ownOf c a).holds unit) : a ≼ₒ unit :=
  ord_of_ownOf_holds (c.inj_unit ▸ h)

end OwnOf

/-! ## Finite maps of names -/

/-- The unit updates to a singleton at a fresh name that satisfies the infinite predicate `P`, of
an element that may depend on the name. -/
theorem UpdateV.genMap_alloc {β : Type _} [ORA β] {P : GName → Prop} (hP : PredInfinite P)
    {f : GName → β} (hf : ∀ γ, P γ → ✓ f γ) :
    UpdateV (unit : GenMap β) fun m => ∃ γ, P γ ∧ m = GenMap.singleton γ (f γ) := fun z hz => by
  rw [unit_left_id] at hz
  obtain ⟨γ, hγ, hPγ⟩ := z.exists_fresh_sat hP.exists_ge
  refine ⟨_, ⟨γ, hPγ, rfl⟩, ?_⟩
  rw [GenMap.op_singleton_comm _ _ hγ]
  exact valid_iff_validN.2 fun _ => GenMap.alter_valid _ (hf γ hPγ).validN hz.validN

/-- A singleton of a discrete algebra takes every nondeterministic update of its element. -/
theorem UpdateV.genMap_singleton {β : Type _} [ORA β] [Discrete β] {γ : GName} {a : β}
    {P : β → Prop} (h : a ~~>: P) :
    UpdateV (GenMap.singleton γ a) fun m => ∃ a', P a' ∧ m = GenMap.singleton γ a' := by
  intro z hz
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

/-! ## Ownership under a name -/

section OwnNamed
variable {M : Type v} [UCMRA M] {A : Type w} [CMRA A] {c : Component (GenMap A) M}
  {γ : GName} {a a' : A}

/-- Ownership of the element `a` under the ghost name `γ`, in the component `c` of finite maps of
names. -/
abbrev ownNamed (c : Component (GenMap A) M) (γ : GName) (a : A) : Pred M :=
  ownOf c (GenMap.singleton γ a)

theorem ownNamed_mono (h : a' ≼ₒ a) : ownNamed c γ a ⊢ ownNamed c γ a' :=
  ownOf_mono (GenMap.singleton_ord_mono _ h)

theorem ownNamed_op : ownNamed c γ (a • a') ⊣⊢ ownNamed c γ a ∗ ownNamed c γ a' := by
  unfold ownNamed
  rw [← GenMap.singleton_map_op]
  exact ownOf_op

theorem ownNamed_valid : ownNamed c γ a ⊢ ⌜✓ a⌝ :=
  ownOf_valid.trans (pure_mono GenMap.singleton_valid_iff.1)

/-- Two elements owned under one name compose to a valid element (Iris-Lean's
`iOwn_cmraValid_op`). -/
theorem ownNamed_valid_op : ownNamed c γ a ∗ ownNamed c γ a' ⊢ ⌜✓ (a • a')⌝ :=
  ownNamed_op.2.trans ownNamed_valid

/-- A fresh name that satisfies the infinite predicate `P`, for any element that is valid there,
which may depend on the name (Iris-Lean's `iOwn_alloc_strong_dep`). -/
theorem ownNamed_alloc_strong {P : GName → Prop} (hP : PredInfinite P) {f : GName → A}
    (hf : ∀ γ, P γ → ✓ f γ) : ⊢ |==> ∃ γ, ⌜P γ⌝ ∧ ownNamed c γ (f γ) := by
  refine (ownOf_unit (c := c)).2.trans <|
    (ownOf_updateV (UpdateV.genMap_alloc hP hf)).trans (BIUpdate.mono ?_)
  refine exists_elim fun _ => pure_elim_left fun ⟨γ, hγ, e⟩ => ?_
  subst e
  exact exists_intro_trans γ (and_intro (pure_intro hγ) .rfl)

/-- A fresh name outside the list `G` (Iris-Lean's `iOwn_alloc_cofinite_dep`). -/
theorem ownNamed_alloc_cofinite (G : List GName) {f : GName → A} (hf : ∀ γ, γ ∉ G → ✓ f γ) :
    ⊢ |==> ∃ γ, ⌜γ ∉ G⌝ ∧ ownNamed c γ (f γ) :=
  ownNamed_alloc_strong (PredInfinite.not_mem G) hf

/-- A fresh name for any valid element, which may depend on the name (Iris-Lean's
`iOwn_alloc_dep`). -/
theorem ownNamed_alloc {f : GName → A} (hf : ∀ γ, ✓ f γ) : ⊢ |==> ∃ γ, ownNamed c γ (f γ) :=
  (ownNamed_alloc_strong PredInfinite.true fun γ _ => hf γ).trans <|
    BIUpdate.mono (exists_mono fun _ => and_elim_r)

theorem ownNamed_update (h : a ~~> a') : ownNamed c γ a ⊢ |==> ownNamed c γ a' :=
  ownOf_update (GenMap.singleton_update h)

/-- Two elements owned under one name update to an update of their composition (Iris-Lean's
`iOwn_update_op`). -/
theorem ownNamed_update_op {a₁ a₂ a' : A} (h : a₁ • a₂ ~~> a') :
    ownNamed c γ a₁ ∗ ownNamed c γ a₂ ⊢ |==> ownNamed c γ a' :=
  ownNamed_op.2.trans (ownNamed_update h)

/-- Ownership under a name takes every nondeterministic update of a discrete algebra (Iris-Lean's
`iOwn_updateP`). -/
theorem ownNamed_updateP [Discrete A] {P : A → Prop} (h : a ~~>: P) :
    ownNamed c γ a ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownNamed c γ a' := by
  refine (ownOf_updateV (UpdateV.genMap_singleton h)).trans (BIUpdate.mono ?_)
  refine exists_elim fun _ => pure_elim_left fun ⟨a', ha', e⟩ => ?_
  subst e
  exact exists_intro_trans a' (and_intro (pure_intro ha') .rfl)

/-- A unit is owned under every name (Iris-Lean's `iOwn_unit`). -/
theorem ownNamed_unit {ε : A} [IsUnit ε] : ⊢ |==> ownNamed c γ ε :=
  (ownOf_unit (c := c)).2.trans (ownOf_update (GenMap.unit_update_singleton γ))

/-! ### The proof mode -/

open Iris.ProofMode

variable {b₁ b₂ : A}

set_option synthInstance.checkSynthOrder false in
/-- An introduction pattern splits the ownership of a composition under a name (Iris-Lean's
`intoSep_own`). -/
instance intoSep_ownNamed [h : IsOp .split a b₁ b₂] :
    IntoSep (ownNamed c γ a) (ownNamed c γ b₁) (ownNamed c γ b₂) where
  into_sep := by rw [h.is_op]; exact ownNamed_op.1

set_option synthInstance.checkSynthOrder false in
/-- An introduction pattern takes either part of the ownership of a composition under a name
(Iris-Lean's `intoAnd_own`). -/
instance intoAnd_ownNamed [h : IsOp .split a b₁ b₂] :
    IntoAnd false (ownNamed c γ a) (ownNamed c γ b₁) (ownNamed c γ b₂) where
  into_and := by rw [h.is_op]; exact ownNamed_op.1.trans sep_and

set_option synthInstance.checkSynthOrder false in
/-- `isplit` proves the ownership of a composition under a name from its parts (Iris-Lean's
`fromSep_own`). -/
instance fromSep_ownNamed [h : IsOp .split a b₁ b₂] :
    FromSep (ownNamed c γ a) (ownNamed c γ b₁) (ownNamed c γ b₂) where
  from_sep := by rw [h.is_op]; exact ownNamed_op.2

set_option synthInstance.checkSynthOrder false in
/-- `icombine … as` makes the ownership of a composition under a name (Iris-Lean's
`combineSepAs_iOwn`). -/
instance combineSepAs_ownNamed [h : IsOp .merge a b₁ b₂] :
    CombineSepAs (ownNamed c γ b₁) (ownNamed c γ b₂) (ownNamed c γ a) where
  combine_sep_as := by rw [h.is_op]; exact ownNamed_op.2

/-- `icombine … gives` gives the validity of the composition of two elements owned under one name
(Iris-Lean's `combineSepGives_iOwn`, whose validity is that of the step index). -/
instance combineSepGives_ownNamed :
    CombineSepGives (ownNamed c γ a) (ownNamed c γ a') iprop(⌜✓ (a • a')⌝) where
  combine_sep_gives := ownNamed_valid_op.trans persistently_pure.2

end OwnNamed

/-! ## Big operations in a component and under a name -/

section BigOp
open Iris.Algebra Iris.Std
variable {M : Type v} [UCMRA M] {A : Type w} [UCMRA A] {K V : Type _} {H : Type _ → Type _}
  [LawfulFiniteMap H K]

/-- Ownership of a big operation over a finite map, in a component, is the ownership of its
parts. -/
theorem ownOf_bigOpM {c : Component A M} (g : K → V → A) (m : H V) :
    ownOf c ([^ op map] k ↦ x ∈ m, g k x) ⊣⊢ [∗map] k ↦ x ∈ m, ownOf c (g k x) := by
  unfold bigSepM bigOpM
  induction toList m with
  | nil => exact ownOf_unit
  | cons _ _ ih => exact ownOf_op.trans (sep_congr_right ih)

variable {c : Component (GenMap A) M} {γ : GName}

/-- Ownership of a big operation over a finite map, under a name, is the ownership of its parts
(Iris-Lean's `bigOpM_iOwn_entail`). -/
theorem ownNamed_bigOpM (g : K → V → A) (m : H V) :
    ownNamed c γ ([^ op map] k ↦ x ∈ m, g k x) ⊢ [∗map] k ↦ x ∈ m, ownNamed c γ (g k x) := by
  unfold bigSepM bigOpM
  induction toList m with
  | nil => exact (ownOf_mono (GenMap.unit_ord_singleton γ unit)).trans ownOf_unit.1
  | cons _ _ ih => exact ownNamed_op.1.trans (sep_mono_right ih)

/-- The ownership of the parts of a big operation over a finite map, under a name, gives the
ownership of the big operation, by a basic update for the empty map (Iris-Lean's
`bigOpM_iOwn` at a map that is not empty, and `iOwn_unit`). -/
theorem bigSepM_ownNamed (g : K → V → A) (m : H V) :
    ([∗map] k ↦ x ∈ m, ownNamed c γ (g k x)) ⊢ |==> ownNamed c γ ([^ op map] k ↦ x ∈ m, g k x) := by
  unfold bigSepM bigOpM
  induction toList m with
  | nil => exact ownNamed_unit (ε := unit)
  | cons _ _ ih =>
    exact (sep_mono_right ih).trans <| bupd_frame_left.trans (BIUpdate.mono ownNamed_op.2)

end BigOp

end NoStepIndex

end
