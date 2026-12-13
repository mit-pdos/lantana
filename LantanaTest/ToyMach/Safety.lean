/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Ranks.Liveness

/-! Tests for the safety half of the toy's theorem: the theorem on the behaviors where every
action is strongly fair, its safety items read at a position, and the axioms of the power
thread's program, the start and the inclusions on traces. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach

open Lantana Lantana.ToyMach
open scoped Lantana.TrProp

/-- Under strong fairness of the three families, at every position of the run with the power on,
the primary does not hold the reservation, and the events so far parse as eras. -/
example (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState)) :
    (τ.now.cfg.2.pow = true → τ.now.cfg.2.m.resv ≠ some .primary) ∧
      ∃ g p, Eras τ.events g p := by
  obtain ⟨-, hw, hr, -⟩ := toy_theorem_of_strongFair τ hbeh hfair hv hp ha hpos hinit
  obtain ⟨g, o, h⟩ := TrProp.always_elim τ hw
  exact ⟨TrProp.always_elim τ hr, g, o.isSome, eras_of_eraBytes h⟩

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.power_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms power_spec

/--
info: 'Lantana.ToyMach.toy_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_start

/--
info: 'Lantana.ToyMach.always_toySpec_external_subset_eventsWellFormed' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms always_toySpec_external_subset_eventsWellFormed

/--
info: 'Lantana.ToyMach.always_toySpec_external_subset_resvSafe' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms always_toySpec_external_subset_resvSafe

end LantanaTest.ToyMach
