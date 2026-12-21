/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Lib.GhostVarAt

/-! # Tests of the ghost variables at a component

The whole of a variable splits in halves by the proof mode's instances of fractions, and two
halves update together and then agree. See `Lantana/Lib/GhostVarAt.lean`. -/

namespace LantanaTest.Lib.GhostVarAt

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana

section GhostVarAt

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The whole of a variable splits in halves, by Iris-Lean's instances of fractions. -/
example (c : Component (Option (GhostVarR Nat)) B) (a : Nat) :
    (ghostVarAt c (.own 1) a : iProp B GF) ⊢
      ghostVarAt c (.own (1 : Qp).half) a ∗ ghostVarAt c (.own (1 : Qp).half) a := by
  iintro ⟨H₁, H₂⟩
  iframe

/-- Two halves update together, and then agree. -/
example (c : Component (Option (GhostVarR Nat)) B) (a₁ a₂ b : Nat) :
    (ghostVarAt c (.own (1 : Qp).half) a₁ ∗ ghostVarAt c (.own (1 : Qp).half) a₂ : iProp B GF) ⊢
      |==> (⌜a₁ = a₂⌝ ∗ ghostVarAt c (DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half) b) := by
  iintro H
  imod ghostVarAt_update_halves_agree b $$ H with ⟨%h, H₁, H₂⟩
  imodintro
  isplitr
  · ipureintro
    exact h
  iapply ghostVarAt_op.2
  iframe H₁ H₂

end GhostVarAt

end LantanaTest.Lib.GhostVarAt
