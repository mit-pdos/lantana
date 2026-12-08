/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.GPaco

/-! # A test of `gpaco` on sets of natural numbers

A counter that must stay positive while it counts up (`step`), and the closure "up to a smaller
positive counter" (`below`), weakly compatible with it. `gfp_step_one` proves `gfp step 1` by
`gpaco_cofix`, one `gpaco_step`, and the closure applied to the coinduction hypothesis. -/

@[expose] public section

namespace NoStepIndex
namespace Lattice
namespace GPacoTest

/-- One step of the counter: `n` is positive and `n + 1` is in `X`. -/
def step (X : Nat → Prop) : Nat → Prop := fun n => 0 < n ∧ X (n + 1)

/-- Up to a smaller positive counter. -/
def below (X : Nat → Prop) : Nat → Prop := fun n => ∃ m, 0 < m ∧ m ≤ n ∧ X m

theorem step_monotone : Monotone step := fun _ _ h _ hn => ⟨hn.1, h _ hn.2⟩

theorem below_monotone : Monotone below :=
  fun _ _ h _ ⟨m, hm, hmn, hx⟩ => ⟨m, hm, hmn, h m hx⟩

theorem below_wcompatible : WCompatible step below where
  mono := below_monotone
  wcompat _ n := fun ⟨m, hm, hmn, _, hr⟩ =>
    ⟨by omega, gpaco_clo below_monotone (n + 1) ⟨m + 1, by omega, by omega, hr⟩⟩

theorem gfp_step_one : gfp step 1 := by
  have h : (fun n => n = 1) ≤ gpaco step below ⊥ ⊥ :=
    gpaco_cofix step_monotone below_monotone fun g' _ hl => le_trans (fun n hn =>
      ⟨by omega, clo_gpaco_le below_monotone (n + 1)
        ⟨1, by omega, by omega, gpaco_base (r := g') 1 (hl 1 rfl)⟩⟩) (gpaco_step step_monotone)
  exact gpaco_bot step_monotone below_wcompatible ▸ h 1 rfl

theorem not_gfp_step_zero : ¬ gfp step 0 :=
  fun h => Nat.lt_irrefl 0 (gfp_unfold_le step_monotone 0 h).1

end GPacoTest
end Lattice
end NoStepIndex
