/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach

/-! Tests of ToyMach with units: a block of boundaries paid from the gas of a unit, the boundary
that the gas refuses, the boundary at the empty bill, a promise made with a unit, the secondary's
wait at a bill of one obligation; and the axioms. -/

namespace LantanaTest.ToyMach.Budget

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach Lantana.ToyMach.Budgeted
open scoped Lantana.Measure

section Rules

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat} {B : OblIds}
  {L : Layer}

/- Two boundaries of a block from one unit: the gas falls from `ℵ` to the rank of `spin` and
then to the rank of `spinLoad`. -/
example (K : IProp GF)
    (hK : K ⊢ wpHartAt γs g h i c B (code .spin) -∗ wpHartAt γs g h i c B (code .spin))
    (stop : False) :
    Budget.unit B L (Depth.above []) ⊢@{IProp GF} K -∗ wpHartAt γs g h i c B secondaryProg := by
  iintro HU HK
  unfold secondaryProg
  iapply wpHartAt_fupd
  imod Budget.enter $$ HU with HG
  imodintro
  iapply wpHartAt_jump_gas (by rank_lt) $$ HG
  inext
  iintro - HG
  iapply hK $$ HK
  simp only [code]
  exact stop.elim

/- The jump back of the loop raises the rank: the gas of the lap does not pay for it. -/
/--
error: rank_lt: the rank of the label is not below the rank of the gas: a wait or a unit has to pay for this boundary
GF : BundledGFunctors
inst✝³ : ModelGS Idx GF
inst✝² : TemporalGS Expr State Event GF
inst✝¹ : ToyGS GF
inst✝ : TemporalInterp Expr State Event GF
γs : EraNames
g : Nat
h : HartId
i : ThreadId
c : Idx → Nat
B : OblIds
L : Layer
d : Depth
⊢ ↑(rank Label.spinAgain) < ↑(rank Label.spinLoad)
-/
#guard_msgs (whitespace := lax) in
example (d : Depth) :
    Budget.gas B L d (rank .spinLoad) ⊢@{IProp GF}
      ▷ (£ 1 -∗ wpHartAt γs g h i c B (code .spinAgain)) -∗
      wpHartAt γs g h i c B (.jump .spinAgain) := by
  iintro HG K
  iapply wpHartAt_jump_gas (by rank_lt) $$ HG
  inext
  iintro Hcr -
  iapply K $$ Hcr

/- A unit of any depth pays a boundary. -/
example (d : Depth) (l : Label) :
    Budget.unit B L d ⊢@{IProp GF} ▷ (£ 1 -∗ wpHartAt γs g h i c B (code l)) -∗
      wpHartAt γs g h i c B (.jump l) := by
  iintro HU K
  iapply wpHartAt_fupd
  imod Budget.pay instr (instr_below d) $$ HU with HP
  imodintro
  iapply wpHartAt_jump_paid $$ HP K

/- A boundary at the empty bill costs nothing. -/
example (l : Label) :
    ⊢@{IProp GF} ▷ (£ 1 -∗ wpHartAt γs g h i c ∅ (code l)) -∗
      wpHartAt γs g h i c ∅ (.jump l) := by
  iintro K
  iapply wpHartAt_jump_paid (L := 0) $$ [] K
  iapply Budget.paid_empty

/- An obligation made with the unit of a depth as its paid cost. -/
example {j : ThreadId} {K : OblIds} {E : CoPset} (ℓ : Layer) (d : Depth) :
    billIs j B ⊢@{IProp GF} thKids j K -∗ |={E}=>m ∃ k, billIs j (B.insert k) ∗
      Budget.unit {k} ℓ d := by
  iintro Hb Hk
  imod bill_obl_new_paid (E := E) ℓ (.call d) $$ Hb Hk with ⟨%k, -, Hb, -, -, -, -, -, HU⟩
  imodintro
  iexists k
  iframe Hb
  iapply (Budget.paid_call d).1 $$ HU

/- The secondary that owes `k`, at its program, with the stores frozen at `[0, 1]`: a unit of `k`
pays the boundary of its entry and the wait, on a witness of `visible i 1` allocated at its
count.  The caller owes the hart at the exit of the loop. -/
example (N : Namespace) {k : OblId} {ℓ : Layer} :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗
      Budget.unit {k} ℓ (Depth.above [spinDepth]) -∗
      (∀ c', wpHartAt γs g .secondary i c' {k} (.jump .spinExit)) -∗
      wpHartAt γs g .secondary i c {k} secondaryProg := by
  iintro #Hst #Hres HU Hexit
  iapply wpHartAt_fupd
  imod Budget.pay (.seq instr (.call spinDepth)) ⟨instr_below _, by depth_lt⟩ $$ HU with HP
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨Hj, HU⟩
  imodintro
  unfold secondaryProg
  iapply wpHartAt_jump_paid $$ Hj
  inext
  iintro -
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply Budgeted.spin_wait_gen N α rfl $$ Hst Hres Hw Hfu [HU] Hexit
  iapply (Budget.paid_call _).1 $$ HU

end Rules

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.Budgeted.paid_instr' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paid_instr

/--
info: 'Lantana.ToyMach.Budgeted.wpHartAt_jump_paid' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_jump_paid

/--
info: 'Lantana.ToyMach.Budgeted.wpHartAt_jump_gas' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_jump_gas

/--
info: 'Lantana.ToyMach.Budgeted.bill_obl_new_paid' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bill_obl_new_paid

/--
info: 'Lantana.ToyMach.Budgeted.wpDevAt_top_wit_acc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.wpDevAt_top_wit_acc

/--
info: 'Lantana.ToyMach.Budgeted.wpDevAt_pop_acc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.wpDevAt_pop_acc

/--
info: 'Lantana.ToyMach.Budgeted.wpDevAt_pop_acc_mupd' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.wpDevAt_pop_acc_mupd

/--
info: 'Lantana.ToyMach.Budgeted.eraPromise_create' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.eraPromise_create

/--
info: 'Lantana.ToyMach.Budgeted.eraRegistry_start' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.eraRegistry_start

/--
info: 'Lantana.ToyMach.Budgeted.wpPower_on_era' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.wpPower_on_era

/--
info: 'Lantana.ToyMach.Budgeted.spin_exit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.spin_exit

/--
info: 'Lantana.ToyMach.Budgeted.spin_wait_inv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.spin_wait_inv

/--
info: 'Lantana.ToyMach.Budgeted.spin_wait_gen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.spin_wait_gen

/--
info: 'Lantana.ToyMach.Budgeted.spin_wait' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.spin_wait

/--
info: 'Lantana.ToyMach.Budgeted.spin_wait_flagStored' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.spin_wait_flagStored

/--
info: 'Lantana.ToyMach.Budgeted.secondary_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.secondary_spec

end LantanaTest.ToyMach.Budget
