/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import NoStepIndex.Model.Ghost.Base

/-! # A base that is a product of two universes

The package's `ownBase_pair` (`NoStepIndex/Model/Ghost/Base.lean`) with the two factors of the
base in two universes: the initial resources of the heap pair its algebra, in `Type`, with the
rest of Lantana's base, in `Type 2`.

## Main statements
`ownBase_pair'` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v₁ v₂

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
