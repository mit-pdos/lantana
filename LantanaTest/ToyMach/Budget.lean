/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach

/-! Tests of ToyMach with units: a block of boundaries paid from the gas of a unit, the boundary
that the gas refuses, the boundary at the empty bill, a promise made with a unit, the secondary's
wait at a bill of one obligation, the device from the power-on with a unit of the depth
`deviceDepth`; and the axioms. -/

namespace LantanaTest.ToyMach.Budget

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach Lantana.ToyMach.Budgeted
open scoped Lantana.Measure

section Rules

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {c : Idx → Nat} {B : OblIds}
  {L : Layer}

/- Two boundaries of a block from one unit, by the tactic: the gas falls from `ℵ` to the rank of
`spin` and then to the rank of `spinLoad`. -/
example :
    resvAlways g γs ⊢@{IProp GF} Budget.unit B L (Depth.above []) -∗
      (Budget.gas B L (Depth.inner []) (rank .spinLoad) -∗
        wpHartAt γs g .secondary i c B (code .spinLoad)) -∗
      wpHartAt γs g .secondary i c B secondaryProg := by
  iintro #Hres HU K
  unfold secondaryProg
  iapply wpHartAt_fupd
  imod Budget.enter $$ HU with HG
  imodintro
  gas_jump HG
  iapply wpHartAt_reserve_resvAlways $$ Hres
  inext
  iintro -
  gas_jump HG
  iapply K $$ HG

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
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply Budgeted.spin_wait_gen N α rfl $$ Hst Hres Hw Hfu [HU] Hexit
  iapply (Budget.paid_call _).1 $$ HU

end Rules

/-! ## The device from the power-on -/

/-- The namespace of the invariant of the events in the test of the device. -/
def devEventsN : Namespace := nroot.@"toyDevBudgetTest"

theorem devEventsN_subset : (↑devEventsN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

section Device

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

variable {g : Nat}

/- The power-on on the registry with a unit of the depth `deviceDepth` in the device's promise,
the events in an invariant and the global formula assumed, and the harts' and the power thread's
weakest preconditions assumed: the invariant on what was sent is allocated after the step, and
the device runs at its thread id from the counts zero with its promise in its bill. -/
example (i : ThreadId) (d₁ d₂ : Depth) :
    inv devEventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF} toyAlways -∗ powerVar g false -∗
      (∀ γs γr k₁, Budgeted.eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ -∗
        wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      (∀ γs γr k₂, Budgeted.eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ -∗
        wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      (∀ γr, powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        wpPower i) -∗
      wpPower i := by
  have hN := devEventsN_subset
  iintro #Hinv #Ht Hp Hw₁ Hw₂ Hw
  iapply Budgeted.wpPower_on_era i g d₁ d₂ deviceDepth $$ Hp
  iintro %es %_ He
  iinv Hinv with HE Hclose₁
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro -
  icases HE with ⟨%es₀, He'⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera Hμ Ho Hp #R Hm Hp₁ Hp₂ Hp₃
  rw [show eraMirror (GF := GF) γs MState.reset =
    iprop(storesHalf γs [0] ∗ resvVar γs none ∗ queueVar γs []) from rfl]
  icases Hμ with ⟨-, -, Hq⟩
  imod sentVar_alloc with ⟨%γ, Hsent, -⟩
  imod inv_alloc (sendN.@g) ∅ (sendContent γs γ) $$ [Hq Ho Hsent] with #Hs
  · inext
    iunfold sendContent
    iexists [], [], []
    iframe Hq Ho Hsent
    ipureintro
    exact ⟨rfl, List.nil_prefix⟩
  ihave #Hs : sendInv g γs γ $$ [Hs]
  · iunfold sendInv
    iexact Hs
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · inext
    iexists _
    iexact He'
  imodintro
  isplitl [Hw₁ Hp₁]
  · iapply Hw₁ $$ Hp₁
  isplitl [Hw₂ Hp₂]
  · iapply Hw₂ $$ Hp₂
  isplitl [Hp₃]
  · iapply Budgeted.dev_spec_era $$ R Hs Ht Hp₃
  · iapply Hw $$ Hp Hm

end Device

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

/--
info: 'Lantana.ToyMach.Budgeted.dev_top_wit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.dev_top_wit

/--
info: 'Lantana.ToyMach.Budgeted.dev_loop' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.dev_loop

/--
info: 'Lantana.ToyMach.Budgeted.dev_spec_era' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.dev_spec_era

end LantanaTest.ToyMach.Budget
