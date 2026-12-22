/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Lib.GhostMapAt
public import Lantana.Prelude.NatMap

/-! # Tests of the ghost maps at a component

Two fractions of the authority agree on the map. See `Lantana/Lib/GhostMapAt.lean`. -/

namespace LantanaTest.Lib.GhostMapAt

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- Two fractions of the authority agree on the map. -/
example (c : Component (GhostMapR Nat Nat NatMap) B) (m₁ m₂ : NatMap Nat) (q₁ q₂ : Qp) :
    (ghostMapAuthAt c (.own q₁) m₁ ∗ ghostMapAuthAt c (.own q₂) m₂ : iProp B GF) ⊢ ⌜m₁ = m₂⌝ := by
  iintro ⟨H₁, H₂⟩
  iapply ghostMapAuthAt_agree $$ [$H₁ $H₂]

end LantanaTest.Lib.GhostMapAt
