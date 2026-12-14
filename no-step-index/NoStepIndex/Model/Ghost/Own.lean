import NoStepIndex.Model.Tower.HasRank

/-! # Components and ownership

A library does not choose the algebras of the world. It asks that its own algebra `A` be a
component of an algebra `B` of the world (`Component A B`): an injection of `A` into `B` that
preserves composition and the unit, preserves and reflects validity, reflects the order, and
preserves updates and the elements that are their own core. An algebra is a component of itself (`Component.refl`) and of a product that has it on
either side (`Component.left`, `Component.right`), and a component of a component is one
(`Component.comp`).

`ownOf c a` owns the element `a` of a component `c` of the world: it owns the image of `a`. Its
laws are proved once, for every component (`ownOf_op`, `ownOf_valid`, `ownOf_updV`,
`ownOf_update`, `ownOf_unit`, `ownOf_persistent`), and every ownership of the tower is a case:
the world `B × ((r : I) → GF (Carrier B GF r))` has the base as a component (`Component.base`)
and the ghost state of every rank `r` (`Component.point r`). `ownBase b` owns the base `b` and
fits at every rank; the components of a library are in `Model/Ghost/In.lean` (at a rank),
`Model/Ghost/Base.lean` (in the base) and `Model/Ghost/Named.lean` (under a name). The unit
world owns only what is below the unit (`ord_unit_of_ownOf_holds`): this is what the limits of
fitting use. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe w u v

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
@[instance_reducible] def comp {C : Type u} [UCMRA C] (d : Component B C) (c : Component A B) : Component A C where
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

/-! ## The components of the world -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

namespace Component

/-- The base is a component of the world. -/
@[instance_reducible] def base : Component B (World I B GF) where
  inj := World.base
  inj_op b b' := (World.base_op b b').symm
  inj_unit := World.base_unit
  valid_inj_iff := World.base_valid_iff
  ord_of_inj_ord h := h.1
  inj_updV h := fun z hz =>
    let ⟨b', hP, hb'⟩ := h z.1 hz.1
    ⟨World.base b', ⟨b', rfl, hP⟩, hb', fun s => hz.2 s⟩
  coreId_inj _ _ := ⟨by rw [World.pcore_eq, World.base_core, core_eqv_self]⟩

/-- The ghost state of rank `r` is a component of the world. -/
@[instance_reducible] def point (r : I) : Component (GF (Carrier B GF r)) (World I B GF) where
  inj := World.point r
  inj_op a a' := (World.point_op r a a').symm
  inj_unit := World.point_unit r
  valid_inj_iff := World.point_valid_iff
  ord_of_inj_ord {a b} h := by
    have h' := h.2 r
    rwa [World.point_snd_self, World.point_snd_self] at h'
  inj_updV {a P} h := fun z hz => by
    have hzr : ✓ (a • z.2 r) := by
      have h' : ✓ ((World.point r a).2 r • z.2 r) := hz.2 r
      rwa [World.point_snd_self] at h'
    obtain ⟨a', hP, ha'⟩ := h (z.2 r) hzr
    refine ⟨World.point r a', ⟨a', rfl, hP⟩, hz.1, fun s => ?_⟩
    by_cases hs : s = r
    · subst hs
      show ✓ ((World.point s a').2 s • z.2 s)
      rw [World.point_snd_self]
      exact ha'
    · show ✓ ((World.point r a').2 s • z.2 s)
      rw [World.point_snd_of_ne hs]
      have h' : ✓ ((World.point r a).2 s • z.2 s) := hz.2 s
      rwa [World.point_snd_of_ne hs] at h'
  coreId_inj a _ := ⟨by rw [World.pcore_eq, World.point_core, core_eqv_self]⟩

end Component

end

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

/-! ## Ownership of the base -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- Ownership of the base `b`. -/
abbrev ownBase (b : B) : IProp I B GF := ownOf Component.base b

/-- The base fits at every rank. -/
theorem fits_ownBase (r : I) (b : B) : Fits r (ownBase b : IProp I B GF) :=
  fits_ownM (livesBelow_base r b)

/-- The base is observed at the least rank. -/
instance HasRank.ownBase (b : B) : HasRank (ownBase b : IProp I B GF) Rank.zero :=
  HasRank.ownM_base b

end

end NoStepIndex

end
