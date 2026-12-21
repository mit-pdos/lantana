/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import NoStepIndex.Model.Ghost.Base

/-! # Ownership in a product

Two laws of the package's ownership (`NoStepIndex/Model/Logic/Own.lean`,
`NoStepIndex/Model/Ghost/Base.lean`) that it does not state, under its binders and in its
namespace: ownership of a pair at a component that is a product (`ownOf_pair`), and the package's
`ownBase_pair` with the two factors of the base in two universes (`ownBase_pair'`): the initial
resources of the heap pair its algebra, in `Type`, with the rest of Lantana's base, in `Type 2`.

## Main statements
`ownOf_pair`, `ownBase_pair'` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v v₁ v₂

/-- Ownership of a pair at a component that is a product is ownership of its two factors. -/
theorem ownOf_pair {M : Type v} [UCMRA M] {A₁ : Type v₁} {A₂ : Type v₂} [UCMRA A₁] [UCMRA A₂]
    {c : Component (A₁ × A₂) M} (a₁ : A₁) (a₂ : A₂) :
    ownOf c (a₁, a₂) ⊣⊢ ownOf (c.comp Component.left) a₁ ∗ ownOf (c.comp Component.right) a₂ := by
  have e : ((a₁, a₂) : A₁ × A₂) = (a₁, unit) • (unit, a₂) :=
    Prod.ext unit_right_id.symm unit_left_id.symm
  rw [e]
  exact ownOf_op

variable {I : Type u} [Rank I] {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂]
  {GF : Type (max u v₁ v₂) → Type (max u v₁ v₂)} [∀ X, UCMRA (GF X)]

/-- Ownership of a pair in a product base is ownership of its two factors. The package's
`ownBase_pair`, with factors in two universes. -/
theorem ownBase_pair' (a : B₁) (b : B₂) :
    (ownBase (a, b) : IProp I (B₁ × B₂) GF) ⊣⊢
      ownBaseIn (B := B₁ × B₂) a ∗ ownBaseIn (B := B₁ × B₂) b := by
  have e : ((a, b) : B₁ × B₂) = (a, unit) • (unit, b) :=
    Prod.ext unit_right_id.symm unit_left_id.symm
  rw [e]
  exact ownOf_op

end NoStepIndex

end
