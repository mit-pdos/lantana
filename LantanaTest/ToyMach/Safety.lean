/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Safety

/-! Tests for the safety half of the toy's theorem: its form on the behaviours where every
action is strongly fair, read item by item, and the axioms of the four programs, the start, the
inclusions on traces and the theorem. -/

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
  obtain ⟨-, hw, hr⟩ := toy_safety_of_strongFair τ hbeh hfair hv hp ha hpos hinit
  obtain ⟨g, o, h⟩ := TrProp.always_elim τ hw
  exact ⟨TrProp.always_elim τ hr, g, o.isSome, eras_of_eraBytes h⟩

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.primaryProg_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primaryProg_spec

/--
info: 'Lantana.ToyMach.secondaryProg_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secondaryProg_spec

/--
info: 'Lantana.ToyMach.dev_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dev_spec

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

/--
info: 'Lantana.ToyMach.toy_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_safety

/--
info: 'Lantana.ToyMach.toy_safety_of_strongFair' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_safety_of_strongFair

end LantanaTest.ToyMach
