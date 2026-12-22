/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Liveness
public import Lantana.ToyMach.System.Programs
public import Lantana.ToyMach.System.World

/-! # ToyMach: the toy's theorem

`toy_theorem_of_start` has the five properties of `Lantana.ToyMach.Spec` from one application of
adequacy, at a signature `S`, to a start at what `S` knows; `toy_theorem` is it at the closed
signature `systemSig` and `toy_start`. `toy_theorem_of_strongFair` asks for strong fairness, and
`toy_corollary` is the plain form where the power eventually stays on.
See `docs/toymach.md`, §4 and §10.

## Main statements
`toy_theorem_of_start`, `toy_theorem`, `toy_theorem_of_strongFair`, `toy_corollary` -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris
open scoped Lantana.TrProp

/-! ## The theorem -/

/-- The toy's theorem from a start of the global formula's reading, always, at what a signature
`S` knows. -/
theorem toy_theorem_of_start (S : Sig)
    (hstart : ⊢@{S.iProp} powerVar 0 false -∗ eventsVar [] -∗ toyStart S.known (□ₜ toySpec))
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ := by
  obtain ⟨h, hs⟩ := toy_adequacy S (□ₜ toySpec) τ hbeh hfair hhold hpos hinit hstart
  exact ⟨hs, always_toySpec_external_subset_eventsWellFormed τ h,
    always_toySpec_external_subset_resvSafe τ h,
    secHaltsLive_of_secHaltsOrOver hbeh (always_toySpec_external_subset_secHaltsOrOver τ h),
    bytesLive_of_devPopsOrOver hbeh (always_toySpec_external_subset_devPopsOrOver τ h)⟩

/-- The toy's theorem: on every fairly scheduled behavior from the initial configuration on which
the declared assumptions hold, no thread is ever stuck, the events are always well formed, the
primary never holds the reservation while the power is on, and in each era the secondary halts
and every byte sent is emitted, or the power goes off. -/
theorem toy_theorem (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ :=
  toy_theorem_of_start systemSig toy_start τ hbeh hfair hhold hpos hinit

/-- The toy's theorem under strong fairness of every action of the three families, in place of the
declared assumptions. -/
theorem toy_theorem_of_strongFair (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ :=
  toy_theorem τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit

/-- The toy's corollary: where the power eventually stays on, from some position on the secondary
of each live era halts and every byte sent is emitted, without "or the power is off". -/
theorem toy_corollary (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hon : powerStaysOn τ) : (◇ₜ (secHaltsPlain ∧ₜ bytesPlain)) τ :=
  have ⟨_, _, _, h₄, h₅⟩ := toy_theorem τ hbeh hfair hhold hpos hinit
  eventually_plain_of_live h₄ h₅ hon

end Lantana.ToyMach
