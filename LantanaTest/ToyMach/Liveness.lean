/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Liveness

/-! Tests for items 4 and 5 and the toy's theorem: the logic's sides of items 4 and 5 read at a
position from an assumed global reading; the theorem under strong fairness, read item by item at
positions, with items 4 and 5 at a position where the power is on; item 4 in the plain form
where the power eventually stays on; the corollary, read at a position from which both items
hold in the plain form; and the axioms. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach

open Lantana Lantana.ToyMach
open scoped Lantana.TrProp Lantana.TrSpec

/-- From the global formula's reading, always: where the power is on in generation `g` and the
secondary of `g` has not halted, the secondary halts later or generation `g` is over. -/
example {GF : Iris.BundledGFunctors} (τ : Trace (EventCfg Expr State Event))
    (h : (□ₛ toySpec (GF := GF)).external τ) (g : Nat) (hl : τ.now.cfg.2.Live g) :
    ∃ m, τ.pos ≤ m ∧ (SecHalted g (τ.seq m).cfg.1 ∨ g < (τ.seq m).cfg.2.gen) := by
  obtain ⟨m, hm, h'⟩ := TrProp.leadsTo_iff.mp
    (always_toySpec_external_subset_secHaltsOrOver τ h g) τ.pos (Nat.le_refl _) hl
  exact ⟨m, hm, h'⟩

/-- From the global formula's reading, always: where era `g` is live with `e` bytes emitted and a
non-empty queue, later it is live and has emitted more than `e` bytes or its queue is empty, or
generation `g` is over. -/
example {GF : Iris.BundledGFunctors} (τ : Trace (EventCfg Expr State Event))
    (h : (□ₛ toySpec (GF := GF)).external τ) (g : Nat) (hl : τ.now.cfg.2.Live g)
    (hq : τ.now.cfg.2.m.queue ≠ []) :
    ∃ m, τ.pos ≤ m ∧ (((τ.seq m).cfg.2.Live g ∧
      ((openBytes τ.events).length < (openBytes ({ τ with pos := m } : Trace _).events).length ∨
        (τ.seq m).cfg.2.m.queue = [])) ∨ g < (τ.seq m).cfg.2.gen) := by
  obtain ⟨m, hm, h'⟩ := TrProp.leadsTo_iff.mp
    (always_toySpec_external_subset_devPopsLive τ h g (openBytes τ.events).length) τ.pos
    (Nat.le_refl _) ⟨hl, rfl, hq⟩
  exact ⟨m, hm, h'⟩

section Theorem

variable (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
  (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
  (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
  (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
  (hinit : (τ.seq 0).cfg = (initPool, initState))

include hbeh hfair hv hp ha hpos hinit

/-- Under strong fairness of the three families, at a position where the power is on in
generation `g`: the primary does not hold the reservation; at that position or later the
secondary of `g` is at `halt` or the power is off; and if a byte is in the queue, at that
position or later one more byte has been emitted or the power is off. -/
example (g n : Nat) (hl : (τ.seq n).cfg.2.Live g) :
    (τ.seq n).cfg.2.m.resv ≠ some .primary ∧
      (∃ m, n ≤ m ∧ ((τ.seq m).cfg.1[3 * g + 2]? = some (.hart g .secondary .halt) ∨
        (τ.seq m).cfg.2.pow = false)) ∧
      ((τ.seq n).cfg.2.m.queue ≠ [] → ∃ m, n ≤ m ∧
        (((τ.seq m).cfg.2.Live g ∧ (openBytes ({ τ with pos := n } : Trace _).events).length <
            (openBytes ({ τ with pos := m } : Trace _).events).length) ∨
          (τ.seq m).cfg.2.pow = false)) := by
  obtain ⟨-, -, hr, h₄, h₅⟩ := toy_theorem_of_strongFair τ hbeh hfair hv hp ha hpos hinit
  obtain ⟨m, hm, h'⟩ := TrProp.leadsTo_iff.mp (h₄ g) n (by omega) hl
  refine ⟨hr n (by omega) hl.1, ⟨m, hm, h'⟩, fun hq => ?_⟩
  obtain ⟨m', hm', h''⟩ := TrProp.leadsTo_iff.mp
    (h₅ g (openBytes ({ τ with pos := n } : Trace _).events).length) n (by omega)
    ⟨hl, Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hq)⟩
  exact ⟨m', hm', h''⟩

/-- Under strong fairness of the three families, where the power eventually stays on: from some
position on, whenever the power is on in generation `g`, eventually the secondary of `g` has
halted; for every `g`. -/
example (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    (◇ₜ (∀ₜ g, (TrProp.state fun σ _ => σ.Live g) ⇝ₜ
      TrProp.state fun _ tp => SecHalted g tp)) τ :=
  eventually_forall_leadsTo_of_secHaltsLive
    (toy_theorem_of_strongFair τ hbeh hfair hv hp ha hpos hinit).2.2.2.1 hon

end Theorem

/-- The corollary, where the power eventually stays on: there is a position from which, wherever
era `g` is live, the secondary of `g` halts later, and wherever it is live with a byte in its
queue, one more byte is emitted later. -/
example (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hon : (◇ₜ □ₜ ¬ₜ TrProp.state fun σ _ => σ.pow = false) τ) :
    ∃ k, ∀ g n, k ≤ n → (τ.seq n).cfg.2.Live g →
      (∃ m, n ≤ m ∧ SecHalted g (τ.seq m).cfg.1) ∧
      ((τ.seq n).cfg.2.m.queue ≠ [] → ∃ m, n ≤ m ∧
        (openBytes ({ τ with pos := n } : Trace _).events).length <
          (openBytes ({ τ with pos := m } : Trace _).events).length) := by
  obtain ⟨k, -, h₄, h₅⟩ := TrProp.eventually_iff.mp
    (toy_corollary τ hbeh hfair hhold hpos hinit hon)
  refine ⟨k, fun g n hn hl => ⟨?_, fun hq => ?_⟩⟩
  · exact TrProp.leadsTo_iff.mp (h₄ g) n hn hl
  · obtain ⟨m, hm, -, h⟩ := TrProp.leadsTo_iff.mp
      (h₅ g (openBytes ({ τ with pos := n } : Trace _).events).length) n hn
      ⟨hl, Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hq)⟩
    exact ⟨m, hm, h⟩

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.always_toySpec_external_subset_secHaltsOrOver' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms always_toySpec_external_subset_secHaltsOrOver

/--
info: 'Lantana.ToyMach.always_toySpec_external_subset_devPopsLive' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms always_toySpec_external_subset_devPopsLive

/--
info: 'Lantana.ToyMach.secHaltsLive_of_secHaltsOrOver' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secHaltsLive_of_secHaltsOrOver

/--
info: 'Lantana.ToyMach.eventually_forall_leadsTo_of_secHaltsLive' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_forall_leadsTo_of_secHaltsLive

/--
info: 'Lantana.ToyMach.toy_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_theorem

/--
info: 'Lantana.ToyMach.toy_theorem_of_strongFair' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_theorem_of_strongFair

/--
info: 'Lantana.ToyMach.toy_corollary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_corollary

/--
info: 'Lantana.ToyMach.power_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms power_spec

end LantanaTest.ToyMach
