module

public import NoStepIndex.Model.Tower.HasRank

/-! # First-order ghost state: the base

The base `B` of the world is a component of it (`Component.base`): first-order state, which holds
no proposition, so owning it fits at every rank, the least included. A library asks that its
algebra `A` be a component of the base (`Component A B`), so the base of a development is the
product of the algebras of its libraries. `ownBase b` owns the base `b` and `ownBaseIn a` an
element of a component, with the laws of `ownOf`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe w u v

section Base
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The base is a component of the world: the left factor of the product. -/
@[instance_reducible] def Component.base : Component B (World I B GF) := Component.left

/-- Ownership of the base `b`. -/
abbrev ownBase (b : B) : IProp I B GF := ownOf Component.base b

theorem fits_ownBase (r : I) (b : B) : Fits r (ownBase b : IProp I B GF) :=
  fits_ownM (livesBelow_base r b)

instance HasRank.ownBase (b : B) : HasRank (ownBase b : IProp I B GF) Rank.zero :=
  HasRank.ownM_base b

variable {A : Type w} [UCMRA A] [Component A B]

/-- Ownership of the element `a` of the component `A` of the base. -/
abbrev ownBaseIn (a : A) : IProp I B GF := ownOf (Component.base.comp inferInstance) a

theorem fits_ownBaseIn (r : I) (a : A) : Fits r (ownBaseIn a : IProp I B GF) :=
  fits_ownM (livesBelow_base r _)

instance HasRank.ownBaseIn (a : A) : HasRank (ownBaseIn a : IProp I B GF) Rank.zero :=
  HasRank.ownM_base _

end Base

/-! ## A base that is a product -/

section Product
variable {I : Type u} [Rank I] {B₁ B₂ : Type v} [UCMRA B₁] [UCMRA B₂]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]

theorem ownBase_pair (a : B₁) (b : B₂) :
    (ownBase (a, b) : IProp I (B₁ × B₂) GF) ⊣⊢
      ownBaseIn (B := B₁ × B₂) a ∗ ownBaseIn (B := B₁ × B₂) b := by
  have e : ((a, b) : B₁ × B₂) = (a, unit) • (unit, b) :=
    Prod.ext unit_right_id.symm unit_left_id.symm
  rw [e]
  exact ownOf_op

end Product

end NoStepIndex

end
