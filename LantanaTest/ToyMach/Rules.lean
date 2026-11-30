/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach

/-! Tests for the toy machine's rules for single instructions: each rule on a two-instruction
program, the secondary's loop (a jump into a reserve, a load and a release, which halts or jumps
back) by Löb induction, the device's loop over its two program points by Löb induction, and the
axioms of the base lemmas and of the rules. -/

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
releases, and halts once it has read `1` or jumps back. -/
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
  iapply wpHart_load
  inext
  iintro %l %t %v %_ - -
  iapply wpHart_release $$ Hr
  inext
  iintro - Hr
  by_cases hv : v = 1
  · rw [ite_eq_left hv]
    iapply wpHart_halt
  · rw [ite_eq_right hv]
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

/-! ## Axioms -/

#print axioms wpHart_of_eraOver
#print axioms wpHart_lift_gen
#print axioms wpHart_lift
#print axioms wpDev_of_eraOver
#print axioms wpDev_lift_gen
#print axioms wpDev_lift
#print axioms wpPower_cut
#print axioms wpPower_on
#print axioms wpHart_send
#print axioms wpHart_store
#print axioms wpHart_load
#print axioms wpHart_reserve
#print axioms wpHart_release
#print axioms wpHart_jump
#print axioms wpHart_halt
#print axioms wpDev_top
#print axioms wpDev_pop

end LantanaTest.ToyMach
