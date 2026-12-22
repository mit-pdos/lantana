/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Temporal.TracePropRules

/-! # Tests of the rules of trace properties

An invariant kept by every step holds always, an until is below a property closed under its
steps, and the least fixed point of a constant function is below the constant.
See `Lantana/Temporal/TracePropRules.lean`. -/

namespace LantanaTest.Temporal.TracePropRules

open Lantana
open scoped Lantana.TrProp

variable {C : Type}

/-- A property that holds at the next position whenever it holds holds always. -/
example (R : TrProp C) (h : R ⊆ ○ₜ R) : R ⊆ □ₜ R :=
  TrProp.always_coind fun τ hR => ⟨hR, h τ hR⟩

/-- An until is below the disjunction of its two sides. -/
example (R S : TrProp C) : (R Uₜ S) ⊆ (R ∨ₜ S) :=
  TrProp.until_ind (fun _ h => Or.inr h) (fun _ h => Or.inl h.1)

/-- The least fixed point of a constant function is below the constant. -/
example (R : TrProp C) : TrProp.lfp (fun _ => R) ⊆ R :=
  TrProp.lfp_ind fun _ h => h

end LantanaTest.Temporal.TracePropRules
