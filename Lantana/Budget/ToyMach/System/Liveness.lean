/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.System.Programs
public import Lantana.ToyMach.System.Liveness

/-! # ToyMach with units: the toy's theorem

The toy's theorem (`toy_theorem`), its form under strong fairness (`toy_theorem_of_strongFair`)
and its corollary (`toy_corollary`), with the statements of `Lantana.ToyMach.System.Liveness`:
`ToyMach.toy_theorem_of_start` at the closed signature `systemSig` and the start of the proofs with
units (`toy_start`).
See `docs/budget.md`, §10.

## Main statements
`toy_theorem`, `toy_theorem_of_strongFair`, `toy_corollary` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris
open scoped Lantana.TrProp

/-- The toy's theorem, as `ToyMach.toy_theorem`, from the proofs with units. -/
theorem toy_theorem (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ :=
  toy_theorem_of_start systemSig toy_start τ hbeh hfair hhold hpos hinit

/-- The toy's theorem under strong fairness, as `ToyMach.toy_theorem_of_strongFair`, from the proofs
with units. -/
theorem toy_theorem_of_strongFair (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ :=
  toy_theorem τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit

/-- The toy's corollary, as `ToyMach.toy_corollary`, from the proofs with units. -/
theorem toy_corollary (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hon : powerStaysOn τ) : (◇ₜ (secHaltsPlain ∧ₜ bytesPlain)) τ :=
  have ⟨_, _, _, h₄, h₅⟩ := toy_theorem τ hbeh hfair hhold hpos hinit
  eventually_plain_of_live h₄ h₅ hon

/-- The three theorems state what the plain ones state. -/
example : @toy_theorem = @ToyMach.toy_theorem := rfl
example : @toy_theorem_of_strongFair = @ToyMach.toy_theorem_of_strongFair := rfl
example : @toy_corollary = @ToyMach.toy_corollary := rfl

end Lantana.ToyMach.Budgeted
