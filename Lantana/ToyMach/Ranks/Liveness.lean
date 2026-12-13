/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Liveness
public import Lantana.ToyMach.Programs
public import Lantana.ToyMach.Ranks.World
public import Lantana.ToyMach.Ranks.Harts
public import Lantana.ToyMach.Ranks.Invariants

/-! # ToyMach: the toy's theorem

`toy_theorem` has the five items from one application of adequacy at the closed world `ToyGF`
to the start (`toy_start`), whose contents are stored at their ranks in the tower;
`toy_theorem_of_strongFair` asks for strong fairness, and `toy_corollary` is the plain form where
the power eventually stays on.
See `docs/toymach.md`, §4 and §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris
open scoped Lantana.TrProp

/-! ## The theorem -/

/-- **The toy's theorem.**  On every behavior from the initial configuration that is fairly
scheduled and on which the declared assumptions hold: no thread is ever stuck; the events so far
are always well formed; while the power is on, the primary never holds the reservation; whenever
the power is on in generation `g`, eventually the secondary of `g` has halted or the power is off;
and every byte sent is eventually emitted or the power is off. -/
theorem toy_theorem (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ := by
  obtain ⟨⟨h₁, h₂, h₄, h₅⟩, h₃⟩ := toy_adequacy_at (□ₜ toySpec)
    (eventsWellFormed ∧ₜ resvSafe ∧ₜ secHaltsOrOver ∧ₜ devPopsLive)
    (TrProp.and_intro always_toySpec_external_subset_eventsWellFormed
      (TrProp.and_intro always_toySpec_external_subset_resvSafe
        (TrProp.and_intro always_toySpec_external_subset_secHaltsOrOver
          always_toySpec_external_subset_devPopsLive)))
    τ hbeh hfair hhold hpos hinit toy_start
  exact ⟨h₃, h₁, h₂, secHaltsLive_of_secHaltsOrOver hbeh h₄, bytesLive_of_devPopsLive hbeh h₅⟩

/-- **The toy's theorem under strong fairness**: on every fairly scheduled behavior from the
initial configuration on which every action of the three families is strongly fair. -/
theorem toy_theorem_of_strongFair (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ :=
  toy_theorem τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit

/-- **The toy's corollary.**  On every behavior as in the toy's theorem on which the power
eventually stays on, from some position on: whenever the power is on in generation `g`,
eventually the secondary of `g` has halted; and whenever era `g` is live and has sent more than
`n` bytes, eventually it has emitted more than `n` bytes; for every `g` and `n`. -/
theorem toy_corollary (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    (◇ₜ ((∀ₜ g, (TrProp.state fun σ _ => σ.Live g) ⇝ₜ TrProp.state fun _ tp => SecHalted g tp) ∧ₜ
      ∀ₜ g n, (TrProp.stateEvents fun σ es _ =>
          σ.Live g ∧ n < (openBytes es).length + σ.m.queue.length)
        ⇝ₜ TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length)) τ :=
  have ⟨_, _, _, h₄, h₅⟩ := toy_theorem τ hbeh hfair hhold hpos hinit
  eventually_plain_of_live h₄ h₅ hon

end Lantana.ToyMach
