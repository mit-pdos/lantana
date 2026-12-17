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
adequacy at the closed world `ToyGF` to a start; `toy_theorem` is it at `toy_start`, whose
contents are stored at their ranks in the tower.  `toy_theorem_of_strongFair` asks for strong
fairness, and `toy_corollary` is the plain form where the power eventually stays on.
See `docs/toymach.md`, §4 and §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris
open scoped Lantana.TrProp

/-! ## The theorem -/

/-- The toy's theorem from a start of the global formula's reading, always, at the closed world;
`toy_theorem` and its copy with units are its two uses. -/
theorem toy_theorem_of_start
    (hstart : ∀ [ModelGS Idx ToyGF] [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢@{IProp ToyGF} powerVar 0 false -∗ eventsVar [] -∗ toyStart (□ₜ toySpec))
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ := by
  obtain ⟨⟨h₁, h₂, h₄, h₅⟩, h₃⟩ := toy_adequacy (□ₜ toySpec)
    (eventsWellFormed ∧ₜ resvSafe ∧ₜ secHaltsOrOver ∧ₜ devPopsOrOver)
    (TrProp.and_intro always_toySpec_external_subset_eventsWellFormed
      (TrProp.and_intro always_toySpec_external_subset_resvSafe
        (TrProp.and_intro always_toySpec_external_subset_secHaltsOrOver
          always_toySpec_external_subset_devPopsOrOver)))
    τ hbeh hfair hhold hpos hinit hstart
  exact ⟨h₃, h₁, h₂, secHaltsLive_of_secHaltsOrOver hbeh h₄, bytesLive_of_devPopsOrOver hbeh h₅⟩

/-- The toy's theorem: on every fairly scheduled behavior from the initial configuration on which
the declared assumptions hold, no thread is ever stuck, the events are always well formed, the
primary never holds the reservation while the power is on, and in each era the secondary halts
and every byte sent is emitted, or the power goes off. -/
theorem toy_theorem (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ :=
  toy_theorem_of_start toy_start τ hbeh hfair hhold hpos hinit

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
