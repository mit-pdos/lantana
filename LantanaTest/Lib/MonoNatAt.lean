/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Lib.MonoNatAt

/-! # Tests of the monotone numbers at a component

`icombine` gives that a lower bound is below the number, with the authority on either side. See
`Lantana/Lib/MonoNatAt.lean`. -/

namespace LantanaTest.Lib.MonoNatAt

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The authority, then a lower bound. -/
example (c : Component MonoNat B) (m n : Nat) :
    (monoNatAuthAt c (.own 1) n ∗ monoNatLbAt c m : iProp B GF) ⊢ ⌜m ≤ n⌝ := by
  iintro ⟨Ha, Hl⟩
  icombine Ha Hl gives %h
  ipureintro
  exact h.2

/-- A lower bound, then the authority. -/
example (c : Component MonoNat B) (m n : Nat) :
    (monoNatLbAt c m ∗ monoNatAuthAt c (.own 1) n : iProp B GF) ⊢ ⌜m ≤ n⌝ := by
  iintro ⟨Hl, Ha⟩
  icombine Hl Ha gives %h
  ipureintro
  exact h.2

end LantanaTest.Lib.MonoNatAt
