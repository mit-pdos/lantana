/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach.Programs
public import Lantana.ToyMach.Liveness
public import Lantana.ToyMach.Ranks.World
public import Lantana.ToyMach.Ranks.Harts
public import Lantana.ToyMach.Ranks.Invariants

/-! # ToyMach with units: the toy's theorem

The toy's theorem (`toy_theorem`), its form under strong fairness (`toy_theorem_of_strongFair`)
and its corollary (`toy_corollary`), with the statements of `Lantana.ToyMach.Liveness`, from the
start of the proofs with units (`toy_start`) at the closed world `ToyGF`, whose contents are
stored at their ranks in the tower.
See `docs/budget.md`, §10. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach.Budgeted

open Iris
open scoped Lantana.TrProp

/-- **The toy's theorem**, as `ToyMach.toy_theorem`, from the proofs with units. -/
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

/-- **The toy's theorem under strong fairness**, as `ToyMach.toy_theorem_of_strongFair`, from the
proofs with units. -/
theorem toy_theorem_of_strongFair (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    noStuck τ ∧ eventsWellFormed τ ∧ resvSafe τ ∧ secHaltsLive τ ∧ bytesLive τ :=
  toy_theorem τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit

/-- **The toy's corollary**, as `ToyMach.toy_corollary`, from the proofs with units. -/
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

end Lantana.ToyMach.Budgeted
