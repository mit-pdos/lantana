/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.ToyMach

/-! Tests of ToyMach with units: a block of boundaries paid from the gas of a unit, the boundary
that the gas refuses, the boundary at the empty bill, an obligation made with a unit under any
thread and under a hart, the device's loop head and the secondary's wait at a bill of one
obligation, the device from the power-on with a unit of the depth `deviceDepth`, the two harts
from the power-on with units of the depths `primaryDepth` and `secondaryDepth`, a promise with a
unit read in the era's registry, the power thread's loop with units of any depths; and the
axioms, those of the toy's theorem from the proofs with units among them. -/

namespace LantanaTest.ToyMach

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
error: rank_lt: the rank of the label is not below the rank of the gas:
a wait or a unit has to pay for this boundary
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

/- An obligation made under a hart joins its bill with a unit of a depth of the caller's
choice. -/
example {K : OblIds} {ℓ : Layer} {m : Prog} (d : Depth) :
    thKids i K ⊢@{IProp GF}
      (∀ k, thKids i (K.insert k) -∗ Budget.unit {k} ℓ d -∗
        wpHartAt γs g h i c (B.insert k) m) -∗
      wpHartAt γs g h i c B m := by
  iintro Hk K
  iapply wpHartAt_bill
  iintro Hb
  imod bill_obl_new_paid ℓ (.call d) $$ Hb Hk with ⟨%k, -, Hb, Hk, -, -, -, -, HU⟩
  imodintro
  iexists _
  iframe Hb
  iapply K $$ Hk
  iapply (Budget.paid_call d).1 $$ HU

/- The device that owes `k`, at its loop head with a witness of its arm: a unit of `k` pays the
wait, and the caller owes the device at its pop arm. -/
example {kw : FairWitId} {e : Nat} {k : OblId} {ℓ : Layer} (α : Fuel) (he : c (.arm i) = e) :
    (∀ c', wpDevAt γs g i c' {k} .pop) ⊢@{IProp GF} Fair.wit kw (.arm i) e -∗
      Fair.fuels kw α ∅ -∗ Budget.unit {k} ℓ topDepth -∗ wpDevAt γs g i c {k} .top :=
  Budgeted.dev_top_wit α he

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

/-- The namespace of the invariant of the events in the tests of the power-on. -/
def budgetEventsN : Namespace := nroot.@"toyBudgetTest"

theorem budgetEventsN_subset : (↑budgetEventsN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

section Device

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

variable {g : Nat}

/- The power-on on the registry with a unit of the depth `deviceDepth` in the device's promise,
the events in an invariant and the global formula assumed, and the harts' and the power thread's
weakest preconditions assumed: the invariant on what was sent is allocated after the step, and
the device runs at its thread id from the counts zero with its promise in its bill. -/
example (i : ThreadId) (d₁ d₂ : Depth) :
    inv budgetEventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF} toyAlways -∗ powerVar g false -∗
      (∀ γs γr k₁, Budgeted.eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ -∗
        wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      (∀ γs γr k₂, Budgeted.eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ -∗
        wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      (∀ γr, powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        wpPower i) -∗
      wpPower i := by
  have hN := budgetEventsN_subset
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

/-! ## The harts from the power-on -/

section Harts

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

variable {g : Nat}

/- The power-on on the registry with a unit of the depths `primaryDepth` and `secondaryDepth` in
the harts' promises, the events in an invariant, the era's invariant on what was sent and its
formula on the reservation allocated by an assumed model update, and the device's and the power
thread's weakest preconditions assumed: the invariant on the flag is allocated after the step,
and the two harts run at their thread ids from the counts zero with their promises in their
bills. -/
example (i : ThreadId) (d₃ : Depth) :
    inv budgetEventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF} powerVar g false -∗
      (∀ γs, resvVar γs none -∗ queueVar γs [] -∗ outShare γs (1 : Qp).half.half [] -∗
        |={∅}=>m ∃ γ, sendInv g γs γ ∗ sentVar γ [] ∗ resvAlways g γs) -∗
      (∀ γs γr k₃, Budgeted.eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ -∗
        wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top) -∗
      (∀ γr, powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        wpPower i) -∗
      wpPower i := by
  have hN := budgetEventsN_subset
  iintro #Hinv Hp Halloc Hd Hw
  iapply Budgeted.wpPower_on_era i g primaryDepth secondaryDepth d₃ $$ Hp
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
  rw [eraMirror_reset]
  icases Hμ with ⟨Hl, Hv, Hq⟩
  imod Halloc $$ Hv Hq Ho with ⟨%γ, #Hs, Hsent, #Hres⟩
  imod Budgeted.storeInv_alloc g γs γr k₁ primaryDepth (E := ∅) $$ Hl Hp₁ with ⟨#HI, Hq, Hpp⟩
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · inext
    iexists _
    iexact He'
  imodintro
  isplitl [Hsent Hq Hpp]
  · iapply Budgeted.primary_spec $$ R HI Hs Hsent Hq Hpp
  isplitl [Hp₂]
  · iapply Budgeted.secondary_spec $$ R HI Hres Hp₂
  isplitl [Hd Hp₃]
  · iapply Hd $$ Hp₃
  · iapply Hw $$ Hp Hm

/- A thread that holds its promise with a unit opens the era's registry without a credit, reads
the promise's layer from the registry, and closes the registry; or finds the era over.  The unit
stays in the promise. -/
example (γr : CrashRegistry.Names) (j : ThreadId) (k : OblId) (t : Promise) (d : Depth)
    (E : CoPset) (hN : ↑(eraRegN.@g) ⊆ E) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} Budgeted.eraPromise γr g j k t d -∗
      |={E}=> Budgeted.eraPromise γr g j k t d ∗
        (Wit.layer k ((eraSpec (GF := GF) g).layer t) ∨ eraOver g) := by
  iintro #R Hp
  imod CrashRegistry.registry_acc ((eraSpec g).regN_subset hN) $$ R with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  · unfold Budgeted.eraPromise
    icases Hp with ⟨Hk, Hown, Hkk, HP, W, HU⟩
    icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
    icases CrashRegistry.layer_lookup ht $$ Ho with ⟨Ho, #W'⟩
    imod Hclose $$ [Ho HL] with -
    · ileft
      iexists tags
      iframe Ho HL
    imodintro
    iframe Hk Hown Hkk HP W HU
    ileft
    iexact W'
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iframe Hp
    iright
    rw [show (eraSpec (GF := GF) g).dead = eraOver g from rfl]
    iexact HD

end Harts

/-! ## The power thread's loop -/

section Power

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/- The power thread's loop on the eras' registries, by Löb induction: the power-on with units of
any depths in the three promises, then the cut; the forked threads' weakest preconditions are
assumed, from the era's certificate, the registry and the threads' promises. -/
example (i : ThreadId) (d₁ d₂ d₃ : Depth) :
    inv eventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF}
      □ (∀ g γs γr k₁, isEra g γs -∗ Budgeted.eraPromise γr g (3 * g + 1) k₁ .flagStored d₁ -∗
        wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      □ (∀ g γs γr k₂, CrashRegistry.registry (eraSpec g) γr -∗
        Budgeted.eraPromise γr g (3 * g + 2) k₂ .secHalts d₂ -∗
        wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      □ (∀ g γs γr k₃, Budgeted.eraPromise γr g (3 * g + 3) k₃ (.devPops 0) d₃ -∗
        wpDevAt γs g (3 * g + 3) (fun _ => 0) {k₃} .top) -∗
      ∀ g, powerVar g false -∗ wpPower i := by
  have hN := eventsN_subset
  iintro #Hinv #Hw₁ #Hw₂ #Hd
  iloeb as IH
  iintro %g Hp
  iapply Budgeted.wpPower_on_era i g d₁ d₂ d₃ $$ Hp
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
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera - - Hp #R Hm Hp₁ Hp₂ Hp₃
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · inext
    iexists _
    iexact He'
  imodintro
  isplitl [Hp₁]
  · iapply Hw₁ $$ Hera Hp₁
  isplitl [Hp₂]
  · iapply Hw₂ $$ R Hp₂
  isplitl [Hp₃]
  · iapply Hd $$ Hp₃
  iapply wpPower_cut_era i g γr (⊤ \ ↑eventsN) (eraRegN_subset_diff_eventsN g) $$ R Hm Hp
  iintro %es₁ %_ He₁
  iinv Hinv with HE Hclose₁
  imodintro
  inext
  iintro -
  icases HE with ⟨%es₂, He₂⟩
  imod eventsVar_update _ _ (es₁ ++ [.powerOff]) $$ He₁ He₂ with ⟨-, He₁, He₂⟩
  imod Hclose₁ $$ [He₂] with -
  · inext
    iexists _
    iexact He₂
  imodintro
  iframe He₁
  iintro Hp -
  iapply IH $$ %(g + 1) Hp

end Power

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

/--
info: 'Lantana.ToyMach.Budgeted.storeInv_alloc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.storeInv_alloc

/--
info: 'Lantana.ToyMach.Budgeted.primary_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.primary_spec

/--
info: 'Lantana.ToyMach.Budgeted.power_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.power_spec

/--
info: 'Lantana.ToyMach.Budgeted.toy_start' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.toy_start

/--
info: 'Lantana.ToyMach.Budgeted.toy_theorem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.toy_theorem

/--
info: 'Lantana.ToyMach.Budgeted.toy_theorem_of_strongFair' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.toy_theorem_of_strongFair

/--
info: 'Lantana.ToyMach.Budgeted.toy_corollary' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.toy_corollary

end LantanaTest.ToyMach
