/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach
public import Lantana.Trace.TemporalFormulaRules

/-! Tests for the toy machine's rules for single instructions: each rule on a two-instruction
program, the secondary's loop (a jump into a reserve, a load and a release, which halts or jumps
back) by Löb induction, the device's loop over its two program points by Löb induction, and the
axioms of the base lemmas and of the rules.  With the fragments in invariants, through the forms
`_acc`: the secondary's loop with the reservation in an invariant, the primary's store with the
stores in one, and the device's loop with the queue and the era's bytes in one invariant and the
events in another whose content is not timeless. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach

section Rules

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId}

/-- A send, then a halt. -/
example (q : List Nat) : queueVar γs q ⊢@{IProp GF} wpHart γs g h (.send 1 .halt) := by
  iintro Hq
  iapply wpHart_send $$ Hq
  inext
  iintro - -
  iapply wpHart_halt

/-- A store, then a halt. -/
example (l : List Nat) : storesHalf γs l ⊢@{IProp GF} wpHart γs g h (.store 1 .halt) := by
  iintro Hl
  iapply wpHart_store $$ Hl
  inext
  iintro - -
  iapply wpHart_halt

/-- A load, then a halt. -/
example : ⊢@{IProp GF} wpHart γs g h (.load fun _ => .halt) := by
  iapply wpHart_load
  inext
  iintro %l %t %v %_ - -
  iapply wpHart_halt

/-- A reserve, then a halt. -/
example (r : Option HartId) : resvVar γs r ⊢@{IProp GF} wpHart γs g h (.reserve .halt) := by
  iintro Hr
  iapply wpHart_reserve $$ Hr
  inext
  iintro - -
  iapply wpHart_halt

/-- A release, then a halt. -/
example (r : Option HartId) : resvVar γs r ⊢@{IProp GF} wpHart γs g h (.release .halt) := by
  iintro Hr
  iapply wpHart_release $$ Hr
  inext
  iintro - -
  iapply wpHart_halt

/-- The secondary's loop, with half of the reservation: it jumps into its code, reserves, loads,
releases, and halts once it has read `1` or jumps back, with a jump after each instruction. -/
example : ⊢@{IProp GF} ∀ r, resvVar γs r -∗ wpHart γs g .secondary secondaryProg := by
  unfold secondaryProg
  iloeb as IH
  iintro %r Hr
  iapply wpHart_jump
  inext
  iintro -
  simp only [code]
  iapply wpHart_reserve $$ Hr
  inext
  iintro - Hr
  iapply wpHart_jump
  inext
  iintro -
  simp only [code]
  iapply wpHart_load
  inext
  iintro %l %t %v %_ - -
  iapply wpHart_jump
  inext
  iintro -
  by_cases hv : v = 1
  · rw [ite_eq_left hv]
    simp only [code]
    iapply wpHart_release $$ Hr
    inext
    iintro - Hr
    iapply wpHart_jump
    inext
    iintro -
    simp only [code]
    iapply wpHart_halt
  · rw [ite_eq_right hv]
    simp only [code]
    iapply wpHart_release $$ Hr
    inext
    iintro - Hr
    iapply IH $$ %none Hr

/-- The device's loop over its two program points, with half of the queue, of the bytes the era
has emitted and of the events so far. -/
example : ⊢@{IProp GF} ∀ q bs es, queueVar γs q -∗ outVar γs bs -∗ eventsVar es -∗
    wpDev γs g .top := by
  iloeb as IH
  iintro %q %bs %es Hq Hb He
  iapply wpDev_top
  inext
  iintro %d %hd -
  rcases hd with rfl | rfl
  · iapply IH $$ %q %bs %es Hq Hb He
  · iapply wpDev_pop $$ Hq Hb He
    inext
    iintro %_ - Hq Hb He
    iapply IH $$ %q.tail %(bs ++ q.take 1) %(es ++ popEvents q) Hq Hb He

end Rules

/-! ## With the fragments in invariants -/

/-- The namespaces of the tests' invariants. -/
def testN : Namespace := nroot.@"toytest"
def testResvN : Namespace := testN.@"resv"
def queueN : Namespace := testN.@"queue"
def testEventsN : Namespace := testN.@"events"

theorem subset_top (N : Namespace) : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

theorem testEventsN_subset : (↑testEventsN : CoPset) ⊆ ⊤ \ ↑queueN := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint testN (by decide : "events" ≠ "queue") p ⟨hp, h'⟩

section Invariants

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

variable {γs : EraNames} {g : Nat} {h : HartId}

/-- The secondary's loop with the reservation in an invariant, opened around the reserve, the load
and the release. -/
example : inv testResvN iprop(∃ r, resvVar γs r) ⊢@{IProp GF}
    wpHart γs g .secondary secondaryProg := by
  have hN := subset_top testResvN
  iintro #Hinv
  unfold secondaryProg
  iloeb as IH
  iapply wpHart_jump
  inext
  iintro -
  simp only [code]
  iapply wpHart_reserve_acc
  iinv Hinv with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  inext
  icases Hr with ⟨%r, Hr⟩
  iexists r
  iframe Hr
  iintro - Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · inext
    iexists _
    iexact Hr
  imodintro
  iapply wpHart_jump
  inext
  iintro -
  simp only [code]
  iapply wpHart_load_acc
  iinv Hinv with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  inext
  iintro %l %t %v %_ - -
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · inext
    iexact Hr
  imodintro
  iapply wpHart_jump
  inext
  iintro -
  have hrel : code (if v = 1 then .spinExit else .spinAgain) =
      .release (.jump (if v = 1 then .stop else .spin)) := by
    by_cases hv : v = 1
    · rw [ite_eq_left hv, ite_eq_left hv]
      rfl
    · rw [ite_eq_right hv, ite_eq_right hv]
      rfl
  rw [hrel]
  iapply wpHart_release_acc
  iinv Hinv with Hr Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  inext
  icases Hr with ⟨%r, Hr⟩
  iexists r
  iframe Hr
  iintro - Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · inext
    iexists _
    iexact Hr
  imodintro
  by_cases hv : v = 1
  · rw [ite_eq_left hv]
    iapply wpHart_jump
    inext
    iintro -
    simp only [code]
    iapply wpHart_halt
  · rw [ite_eq_right hv]
    iexact IH

/-- The primary's store with the stores in an invariant: a blocked store closes the invariant and
retries, by Löb induction. -/
example : inv testResvN iprop(∃ l, storesHalf γs l) ⊢@{IProp GF}
    wpHart γs g .primary (.store 1 .halt) := by
  have hN := subset_top testResvN
  iintro #Hinv
  iloeb as IH
  iapply wpHart_store_acc
  iinv Hinv with Hl Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  inext
  icases Hl with ⟨%l, Hl⟩
  iexists l
  iframe Hl
  isplit
  · iintro - Hl
    imod Hclose'
    imod Hclose $$ [Hl] with -
    · inext
      iexists _
      iexact Hl
    imodintro
    iapply wpHart_halt
  · iintro - Hl
    imod Hclose'
    imod Hclose $$ [Hl] with -
    · inext
      iexists _
      iexact Hl
    imodintro
    iexact IH

/-- The device's loop with the queue and the era's bytes in one invariant and the events in
another, whose content `R` need not be timeless: the pop opens both. -/
example (R : IProp GF) :
    inv queueN iprop(∃ q bs, queueVar γs q ∗ outVar γs bs) ⊢@{IProp GF}
      inv testEventsN iprop(∃ es, eventsVar es ∗ R) -∗ wpDev γs g .top := by
  have hN := subset_top queueN
  have hN' := testEventsN_subset
  iintro #HinvQ #HinvE
  iloeb as IH
  iapply wpDev_top
  inext
  iintro %d %hd -
  rcases hd with rfl | rfl
  · iexact IH
  · iapply wpDev_pop_acc
    iinv HinvQ with HQ Hclose₁
    iinv HinvE with HE Hclose₂
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    inext
    icases HQ with ⟨%q, %bs, Hq, Hb⟩
    icases HE with ⟨%es, He, HR⟩
    iexists q, bs, es
    iframe Hq Hb He
    iintro %_ - Hq Hb He
    imod Hclose
    imod Hclose₂ $$ [He HR] with -
    · inext
      iexists _
      iframe He HR
    imod Hclose₁ $$ [Hq Hb] with -
    · inext
      iexists _, _
      iframe Hq Hb
    imodintro
    iexact IH

end Invariants

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.wpHart_of_eraOver' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_of_eraOver

/--
info: 'Lantana.ToyMach.wpHart_lift_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_lift_gen

/--
info: 'Lantana.ToyMach.wpHart_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_lift

/--
info: 'Lantana.ToyMach.wpDev_of_eraOver' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDev_of_eraOver

/--
info: 'Lantana.ToyMach.wpDev_lift_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDev_lift_gen

/--
info: 'Lantana.ToyMach.wpDev_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDev_lift

/--
info: 'Lantana.ToyMach.wpHart_send' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_send

/--
info: 'Lantana.ToyMach.wpHart_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_store

/--
info: 'Lantana.ToyMach.wpHart_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_load

/--
info: 'Lantana.ToyMach.wpHart_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_reserve

/--
info: 'Lantana.ToyMach.wpHart_release' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_release

/--
info: 'Lantana.ToyMach.wpHart_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_jump

/--
info: 'Lantana.ToyMach.wpHart_halt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_halt

/--
info: 'Lantana.ToyMach.wpDev_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDev_top

/--
info: 'Lantana.ToyMach.wpDev_pop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDev_pop

/--
info: 'Lantana.ToyMach.wpHart_send_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_send_acc

/--
info: 'Lantana.ToyMach.wpHart_store_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_store_acc

/--
info: 'Lantana.ToyMach.wpHart_load_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_load_acc

/--
info: 'Lantana.ToyMach.wpHart_reserve_acc' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_reserve_acc

/--
info: 'Lantana.ToyMach.wpHart_release_acc' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHart_release_acc

/--
info: 'Lantana.ToyMach.wpDev_top_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDev_top_acc

/--
info: 'Lantana.ToyMach.wpDev_pop_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDev_pop_acc

end LantanaTest.ToyMach
