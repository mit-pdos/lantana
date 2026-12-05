/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests of the budget framework: what the gas tactics refuse, the size of code with a function
that is a variable, the comparisons of layers, and the axioms of the core and of the ported
end-to-end corollaries. -/

namespace LantanaTest.Budget

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Lantana.HeapLang.Examples
open scoped Lantana.Measure

/-- `rec spin x := spin x`. -/
def spin : Val := hl_val(rec spin x := spin x)

/-- `λ f, f (); f ()`. -/
def twice : Val := hl_val(λ f, f #(); f #())

section Gas
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

/- The second step into `spin` leaves as much code as there was: the gas does not pay for it. -/
/--
error: gas_step: the code that is left has the size 2, which is not below 2: a spec has to pay for it
-/
#guard_msgs in
example (L : Layer) (i : ThreadId) (G : OblIds) (C : List ECtxItem) (Φ : Val → IProp GF)
    (stop : False) :
    threadExpr i C hl(v(&spin) #()) ⊢ thCarriers i G -∗ Budget.unit G L (Depth.above []) -∗
      lWP hl(v(&spin) #()) @ i {{ Φ }} := by
  iintro HT HG HB
  imod Budget.enter $$ HB with HGas
  unfold spin
  gas_step
  lwp_expr_simp
  gas_step
  exact stop.elim

/- A function that is a variable counts nothing: the calls of `f` are paid by its spec. -/
example (L : Layer) (i : ThreadId) (G : OblIds) (C : List ECtxItem) (Φ : Val → IProp GF)
    (f : Val) (d : Depth) (stop : False) :
    threadExpr i C hl(v(&twice) v(&f)) ⊢ thCarriers i G -∗ Budget.unit G L (Depth.above [d]) -∗
      lWP hl(v(&twice) v(&f)) @ i {{ Φ }} := by
  iintro HT HG HB
  imod Budget.enter $$ HB with HGas
  unfold twice
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&f) #()) HT
  gas_unit HU : d
  exact stop.elim

/- A call of a function of a depth that the gas does not cover is refused. -/
/--
error: gas_unit: the depth of the call is not known to be at or below the depth of the gas: the depth of the function has to list it
-/
#guard_msgs (substring := true) in
example (L : Layer) (i : ThreadId) (G : OblIds) (C : List ECtxItem) (Φ : Val → IProp GF)
    (f : Val) (d : Depth) (stop : False) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i G -∗ Budget.unit G L (Depth.above []) -∗
      lWP hl(v(&f) #()) @ i {{ Φ }} := by
  iintro HT HG HB
  imod Budget.enter $$ HB with HGas
  gas_unit HU : d
  exact stop.elim

/- A bill with one more obligation is paid by the gas of the bill and the gas of the obligation,
and stays paid when the obligation is erased. -/
example (L L' : Layer) (h : L' ≤ L) (i : ThreadId) (G : OblIds) (k : OblId) (C : List ECtxItem)
    (Φ : Val → IProp GF) (f : Val) (d : Depth) (stop : False) :
    threadExpr i C hl(v(&twice) v(&f)) ⊢ thCarriers i (G.insert k) -∗
      Budget.gas G L (Depth.inner [d]) ℵ -∗ Budget.gas {k} L' (Depth.inner [d]) ℵ -∗
      (thCarriers i (G.insert k) -∗ thCarriers i ((G.insert k).erase k)) -∗
      lWP hl(v(&twice) v(&f)) @ i {{ Φ }} := by
  iintro HT HG HGas HGk Hk
  unfold twice
  gas_step
  lwp_expr_simp
  ihave HG := Hk $$ HG
  lwp_bind hl(v(&f) #()) HT
  gas_unit HU : d at L'
  exact stop.elim

/- A bill of two obligations is paid by one gas for each. -/
example (i : ThreadId) (k₁ k₂ : OblId) (C : List ECtxItem) (Φ : Val → IProp GF) (f : Val)
    (d : Depth) (stop : False) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i {k₁, k₂} -∗ Budget.gas {k₁} 2 d ℵ -∗
      Budget.gas {k₂} 1 d ℵ -∗ lWP hl(v(&f) #()) @ i {{ Φ }} := by
  iintro HT HG H₁ H₂
  gas_unit HU at 0
  exact stop.elim

/- A unit above the layer of a gas is refused. -/
/--
error: gas_unit: the layer of the unit is not known to be at or below the layer of the gas
-/
#guard_msgs (substring := true) in
example (i : ThreadId) (k₁ k₂ : OblId) (C : List ECtxItem) (Φ : Val → IProp GF) (f : Val)
    (d : Depth) (stop : False) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i {k₁, k₂} -∗ Budget.gas {k₁} 2 d ℵ -∗
      Budget.gas {k₂} 1 d ℵ -∗ lWP hl(v(&f) #()) @ i {{ Φ }} := by
  iintro HT HG H₁ H₂
  gas_unit HU at 2
  exact stop.elim

/- Gases at different layers give a unit only at a layer that is named. -/
/--
error: gas_unit: the gases of the bill are at different layers: give the layer of the unit (gas_unit HB : d' at L')
-/
#guard_msgs in
example (i : ThreadId) (k₁ k₂ : OblId) (C : List ECtxItem) (Φ : Val → IProp GF) (f : Val)
    (d : Depth) (stop : False) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i {k₁, k₂} -∗ Budget.gas {k₁} 2 d ℵ -∗
      Budget.gas {k₂} 1 d ℵ -∗ lWP hl(v(&f) #()) @ i {{ Φ }} := by
  iintro HT HG H₁ H₂
  gas_unit HU
  exact stop.elim

/- A bill that no gas pays is refused. -/
/--
error: gas_fuel: no gas of the bill
-/
#guard_msgs (substring := true) in
example (i : ThreadId) (k₁ k₂ : OblId) (C : List ECtxItem) (Φ : Val → IProp GF) (f : Val)
    (d : Depth) (stop : False) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i {k₁, k₂} -∗ Budget.gas {k₁} 2 d ℵ -∗
      lWP hl(v(&f) #()) @ i {{ Φ }} := by
  iintro HT HG H₁
  gas_fuel HF
  exact stop.elim

end Gas

/-! The layer tactics compare layers written with numerals and `succ`, go down a successor and
through hypotheses, and refuse a comparison that does not hold. -/

section Layers

/-- A layer that is a numeral. -/
abbrev lowLayer : Layer := 2

/-- A layer that is written with `succ`. -/
abbrev highLayer : Layer := (3 : Layer).succ.succ.succ

example : lowLayer < highLayer := by layer_lt
example : lowLayer ≤ highLayer := by layer_le
example : (3 : Layer).succ.succ < highLayer := by layer_lt
example : highLayer < highLayer.succ := by layer_lt
example : highLayer < 7 := by layer_lt
example : (3 : Layer) ≤ 3 := by layer_le
example : (5 : Layer) < Ordinals.Ordinal.omega := by layer_lt
example (L : Layer) (h : highLayer < L) : lowLayer < L := by layer_lt
example (L : Layer) (h : highLayer ≤ L) : lowLayer < L := by layer_lt
example (L L' : Layer) (h : highLayer < L) (h' : L ≤ L') : lowLayer ≤ L' := by layer_le
example (ℓ : Layer) : ℓ < ℓ.succ.succ := by layer_lt
example (ℓ : Layer) : ℓ ≤ ℓ := by layer_le
example (ℓ : Layer) : 0 ≤ ℓ := by layer_le
example (ℓ L : Layer) (h : ℓ.succ < L) : ℓ < L := by layer_lt
example (ℓ L : Layer) (h : ℓ < L) : ℓ.succ ≤ L := by layer_le
example (ℓ L : Layer) (h : ℓ < L) : 0 < L := by layer_lt
example (ℓ₁ ℓ₂ L : Layer) (h₁ : ℓ₁ < ℓ₂) (h₂ : ℓ₂ ≤ L) : ℓ₁ < L := by layer_lt

/-- error: layer_lt: the layer 6 is not below the layer 2 -/
#guard_msgs in
example : highLayer < lowLayer := by layer_lt

/--
error: layer_lt: the layer
  L
is not known to be below the layer
  ℓ
-/
#guard_msgs in
example (ℓ L : Layer) (h : ℓ < L) : L < ℓ := by layer_lt

/--
error: layer_le: the layer
  L
is not known to be at or below the layer
  ℓ
-/
#guard_msgs in
example (ℓ L : Layer) (h : ℓ < L) : L ≤ ℓ := by layer_le

/- A layer that is not known yet is not chosen by the tactic. -/
/--
error: layer_lt: a layer of the comparison
  lowLayer < ?L
is not known yet: give the layer to the rule that asks the comparison
-/
#guard_msgs in
example : ∃ L : Layer, lowLayer < L := ⟨?L, by layer_lt⟩

end Layers

/-! The unit pays every cost below it, and the ported end-to-end corollaries hold, from the
standard axioms only. A port that has no client is checked at its main specification. -/

/--
info: 'Lantana.Budget.Cost.measure_le_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Budget.Cost.measure_le_unit

/--
info: 'Lantana.Budget.gas_pay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Budget.gas_pay

/--
info: 'Lantana.Budget.enter_wait_gas' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Budget.enter_wait_gas

/--
info: 'Lantana.Budget.paid_large' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Budget.paid_large

/--
info: 'Lantana.Budget.paid_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Budget.paid_empty

/--
info: 'Lantana.HeapLang.Examples.FlagFork.Budgeted.main_liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagFork.Budgeted.main_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.FlagClient.Budgeted.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagClient.Budgeted.liveness_safety

/--
info: 'Lantana.HeapLang.Examples.Coin.Budgeted.adequacy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coin.Budgeted.adequacy

/--
info: 'Lantana.HeapLang.Examples.CertDischarge.Budgeted.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertDischarge.Budgeted.liveness_safety

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.Budgeted.flagClient_liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagStableClient.Budgeted.flagClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.Budgeted.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HandoffClient.Budgeted.liveness_safety

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted.handoffClient_liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HandoffFlagStableClient.Budgeted.handoffClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.TicketLock2Client.Budgeted.ticketLockClient_liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TicketLock2Client.Budgeted.ticketLockClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.Nondet.Budgeted.nondet_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Nondet.Budgeted.nondet_spec

/--
info: 'Lantana.HeapLang.Examples.ExtendedInt.Budgeted.lwp_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExtendedInt.Budgeted.lwp_lt

/--
info: 'Lantana.HeapLang.Examples.TicketLock.Budgeted.acquire_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TicketLock.Budgeted.acquire_spec

/--
info: 'Lantana.HeapLang.Examples.TicketLockMono.Budgeted.acquire_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TicketLockMono.Budgeted.acquire_spec

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.Budgeted.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TaskQueueClient.Budgeted.liveness_safety

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted.taskQueueClient_liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TaskQueueFlagStableClient.Budgeted.taskQueueClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted.taskQueueClient_flag_stays' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TaskQueueFlagStableClient.Budgeted.taskQueueClient_flag_stays

end LantanaTest.Budget
