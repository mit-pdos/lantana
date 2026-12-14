import NoStepIndex.Model.Ghost.Own

/-! # First-order ghost state: the base

The base `B` of the world is first-order state: it holds no proposition, and owning it fits at
every rank, the least included. `ownBase b` owns the base `b`. A library does not choose the
base. It asks that its algebra `A` be a component of it (`Component A B`,
`Model/Ghost/Own.lean`), so the base of a development is the product of the algebras of its
libraries. `ownBaseIn a` owns an element of a component. Both have the laws of `ownOf`. Names in
the base are in `Model/Ghost/Named.lean`. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe w u v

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
