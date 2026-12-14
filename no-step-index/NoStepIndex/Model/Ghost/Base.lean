import NoStepIndex.Model.Tower.HasRank

/-! # First-order ghost state: the base

The world of the tower, `B × ((r : I) → GF (Carrier B GF r))`, has two components
(`Component`, `Model/Logic/Own.lean`): the base (`Component.base`) and the ghost state of every
rank (`Component.point r`, `Model/Ghost/In.lean`). Every ownership of the tower is `ownOf` at one
of them, through the component of a library: in the base, at a rank, and under a name
(`Model/Ghost/Named.lean`).

The base `B` of the world is first-order state: it holds no proposition, and owning it fits at
every rank, the least included. `ownBase b` owns the base `b`. A library does not choose the
base. It asks that its algebra `A` be a component of it (`Component A B`), so the base of a
development is the product of the algebras of its libraries. `ownBaseIn a` owns an element of a
component. Both have the laws of `ownOf`. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe w u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The base is a component of the world. -/
@[instance_reducible] def Component.base : Component B (World I B GF) where
  inj := World.base
  inj_op b b' := (World.base_op b b').symm
  inj_unit := World.base_unit
  valid_inj_iff := World.base_valid_iff
  ord_of_inj_ord h := h.1
  inj_updV h := fun z hz =>
    let ⟨b', hP, hb'⟩ := h z.1 hz.1
    ⟨World.base b', ⟨b', rfl, hP⟩, hb', fun s => hz.2 s⟩
  coreId_inj _ _ := ⟨by rw [World.pcore_eq, World.base_core, core_eqv_self]⟩

/-- Ownership of the base `b`. -/
abbrev ownBase (b : B) : IProp I B GF := ownOf Component.base b

/-- The base fits at every rank. -/
theorem fits_ownBase (r : I) (b : B) : Fits r (ownBase b : IProp I B GF) :=
  fits_ownM (livesBelow_base r b)

/-- The base is observed at the least rank. -/
instance HasRank.ownBase (b : B) : HasRank (ownBase b : IProp I B GF) Rank.zero :=
  HasRank.ownM_base b

variable {A : Type w} [UCMRA A] [Component A B]

/-- Ownership of the element `a` of the component `A` of the base. -/
abbrev ownBaseIn (a : A) : IProp I B GF := ownOf (Component.base.comp inferInstance) a

/-- A component of the base fits at every rank. -/
theorem fits_ownBaseIn (r : I) (a : A) : Fits r (ownBaseIn a : IProp I B GF) :=
  fits_ownM (livesBelow_base r _)

/-- A component of the base is observed at the least rank. -/
instance HasRank.ownBaseIn (a : A) : HasRank (ownBaseIn a : IProp I B GF) Rank.zero :=
  HasRank.ownM_base _

end

/-! ## A base that is a product -/

section
variable {I : Type u} [Rank I] {B₁ B₂ : Type v} [UCMRA B₁] [UCMRA B₂]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]

/-- Ownership of an element of a product is ownership of its two components. -/
theorem ownBase_pair (a : B₁) (b : B₂) :
    (ownBase (a, b) : IProp I (B₁ × B₂) GF) ⊣⊢
      ownBaseIn (B := B₁ × B₂) a ∗ ownBaseIn (B := B₁ × B₂) b := by
  have e : ((a, b) : B₁ × B₂) = (a, unit) • (unit, b) :=
    Prod.ext unit_right_id.symm unit_left_id.symm
  rw [e]
  exact ownOf_op

end

end NoStepIndex

end
