/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Wait
public import Lantana.ToyMach.Ranks.Invariants
public import Lantana.ToyMach.Ranks.AtWorld

/-! Tests for the bill and its fuel: a hart that owes an obligation and runs three instructions
that move on, paid by the ledger; the secondary that owes an obligation, whose first boundaries
are paid from its reserve and whose later laps are paid from the witness's package, filled with
`lapPackage_fair_fill`; a store at a bill of one obligation that names no fuel, since the ledger
pays a blocked store as well; the device's loop head with a reserve and a witness of `arm i`; the
two ledger operations, as model updates in front of a thread's weakest precondition: an
obligation made under a hart from its children, then discharged, which takes it out of the bill,
or paid for by the ledger at the hart's next instruction, or made with the children in an
invariant that stays open, the same for the device, and an obligation made by the power thread
under another thread's bill; and the axioms of the base lemmas, the fairness part of a hart's
entry, the ledger's operations, the rules that ask fuel and the wait. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open scoped Lantana.Measure

section Bill

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}

/-! ## The ledger pays -/

/-- A hart that owes `k` sends a byte, then takes and frees the reservation: each instruction
moves on, and the ledger pays it at the rank of the program. -/
example {c : Idx → Nat} {k : OblId} {b : Nat} {q : List Nat} {r : Option HartId} {m : Prog} :
    queueVar γs q ⊢@{IProp GF} resvVar γs r -∗
      (queueVar γs (q ++ [b]) -∗ resvVar γs none -∗ wpHartAt γs g h i c {k} m) -∗
      wpHartAt γs g h i c {k} (.send b (.reserve (.release m))) := by
  iintro Hq Hr K
  iapply wpHartAt_send_acc
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists q
  iframe Hq
  iintro Hq
  imod Hclose
  imodintro
  iapply wpHartAt_reserve_acc
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose
  imodintro
  iapply wpHartAt_release_acc
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists _
  iframe Hr
  iintro Hr
  imod Hclose
  imodintro
  iapply K $$ Hq Hr

/-! ## The reserve pays, and a credit refills it -/

/-- The secondary that owes `k`, at its program, with the stores frozen at `[0, 1]`: its
reserve pays the boundary of its entry and the boundary in front of its first load; the witness
of `visible i 1` is allocated at its count, and its package collects the three boundaries of a
lap per credit.  The caller owes the hart at the exit of the loop. -/
example (N : Namespace) {c : Idx → Nat} {k : OblId} {ℓ : Layer} :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗ lapFuels {k} 2 -∗
      Obl.fuel k ℓ (lapMeasure 3 * ▽) -∗
      (∀ c', wpHartAt γs g .secondary i c' {k} (.jump .spinExit)) -∗
      wpHartAt γs g .secondary i c {k} secondaryProg := by
  iintro #Hst #Hres Hlap Hp Hexit
  icases (lapFuels_succ {k} 1).1 $$ Hlap with ⟨Hf₁, Hlap⟩
  icases (lapFuels_succ {k} 0).1 $$ Hlap with ⟨Hf₂, -⟩
  unfold secondaryProg
  iapply wpHartAt_jump $$ Hf₁
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpHartAt_fupd
  imod lapPackage_fair_fill kw α {k} ℓ 3 $$ Hfu [Hp] with Hfu
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact Hp
  imodintro
  iapply spin_wait_obl N α rfl $$ Hst Hres Hw Hfu Hf₂ Hexit

/-- The primary that owes `k`, at its store, with no fuel at hand: the ledger pays the store
and a blocked store, which stays at the store and retries, by coinduction. -/
example {c : Idx → Nat} {k : OblId} {l : List Nat} :
    storesHalf γs l ⊢@{IProp GF}
      (storesHalf γs (l ++ [1]) -∗ wpHartAt γs g .primary i c {k} .halt) -∗
      wpHartAt γs g .primary i c {k} (.store 1 .halt) := by
  iintro Hl K
  iapply (wpHartAt_coind (c := fun _ : Unit => c) (B := fun _ => ({k} : OblIds))
    (m := fun _ => Prog.store 1 .halt)
    (I := fun _ => iprop(storesHalf γs l ∗
      (storesHalf γs (l ++ [1]) -∗ wpHartAt γs g .primary i c {k} .halt)))) $$ [] %() [Hl K]
  rotate_left
  · iframe Hl K
  iintro !> %gh' %hg #IH %_ ⟨Hl, K⟩
  iapply wpHartAt_store_acc
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists l
  iframe Hl
  isplit
  · iintro Hl
    imod Hclose
    imodintro
    iapply wpHartAt_hyp_mono hg hg
    iapply K $$ Hl
  · iintro Hl
    imod Hclose
    imodintro
    iapply IH $$ %()
    iframe Hl K

/-- The device that owes `k`, at its loop head, with a witness of its arm whose package carries a
large unit of `k`: an idle step spends the large unit of the reserve, and its credit buys it
back; the step to the pop arm is paid by the ledger and gives it back, by induction on the
budget. -/
example {kw : FairWitId} {e : Nat} {k : OblId} {ℓ : Layer} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      (∀ c', Obl.fuels {k} ℵ -∗ wpDevAt γs g i c' {k} .pop) ⊢@{IProp GF} Fair.wit kw (.arm i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (ℓ, ℵ)) -∗ Obl.fuels {k} ℵ -∗
        wpDevAt γs g i c {k} .top := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c he
    iintro Hd #Hw Hfu Hf
    iapply wpDevAt_top_wit_acc he $$ Hw Hf
    iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplit
    · iintro Hf
      imod Hclose
      imodintro
      iapply Hd $$ Hf
    · iintro Hcr
      imod Hclose
      imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      ihave Hf := fuels_singleton_of_package k ℓ ℵ rfl $$ HP
      imodintro
      iapply IH α₀ hlt c he $$ Hd Hw Hfu Hf

/-! ## The fuel of a lap -/

/-- The fuel of a lap of two instructions is two large units of each obligation. -/
example {B : OblIds} :
    (lapFuels B 2 : IProp GF) ⊢ Obl.fuels B hartLarge ∗ Obl.fuels B hartLarge := by
  iintro H
  icases (lapFuels_succ B 1).1 $$ H with ⟨H₁, H⟩
  icases (lapFuels_succ B 0).1 $$ H with ⟨H₂, -⟩
  iframe H₁ H₂

/-- A witness on an obligation at a lower layer pays a lap of `n` instructions at each credit,
once its package is filled from the fuel of the bill. -/
example {k : OblId} {α : Fuel} {B : OblIds} {n : Nat} :
    Wit.fuels k 0 α ∅ ⊢@{IProp GF} ([∗set] f ∈ B, Obl.fuel f 1 (lapMeasure n * ▽)) -∗
      Wit.cred k 1 ==∗ lapFuels B n := by
  iintro Hfu Hp Hcr
  imod lapPackage_fill k 0 α B 1 n Ordinals.Ordinal.zero_lt_one $$ Hfu Hp with Hfu
  imod lapPackage_refill k 0 α B 1 n $$ Hfu Hcr with ⟨%α₀, %_, -, Hlap⟩
  imodintro
  iexact Hlap

/-- The exit of the secondary's loop at the empty bill costs nothing. -/
example {c : Idx → Nat} :
    resvAlways g γs ⊢@{IProp GF} wpHartAt γs g .secondary i c ∅ (.jump .spinExit) := by
  iintro #Hres
  iapply spin_exit $$ Hres []
  · iapply lapFuels_empty
  iapply wpHartAt_halt

/-! ## The ledger's operations -/

/-- An obligation `k` made under a hart, from its children, joins its bill with a reserve of the
caller's choice; discharged at once below the hart, it leaves the bill again. -/
example {c : Idx → Nat} {K B : OblIds} {ℓ : Layer} {μ : Measure} {m : Prog} :
    thKids i K ⊢@{IProp GF}
      (∀ k, thKids i ((K.insert k).erase k) -∗ Obl.fuel k ℓ μ -∗
        wpHartAt γs g h i c ((B.insert k).erase k) m) -∗
      wpHartAt γs g h i c B m := by
  iintro Hk K
  iapply wpHartAt_bill
  iintro Hb
  imod bill_obl_new ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, Hkk, Ha, -, Hf⟩
  imod Obl.discharge_leaf ⊤ (.thread i) (K.insert k) k Std.ExtTreeSet.mem_insert_self $$
    Hk Hkk Ha with ⟨Hk, #Hd⟩
  imod bill_erase_discharged $$ Hb Hd with Hb
  imodintro
  iexists _
  iframe Hb
  iapply K $$ Hk Hf

/-- An obligation made under a hart joins its bill with fuel at the rank of the program, so the
hart's next instruction, which moves on, is paid for it by the ledger. -/
example {c : Idx → Nat} {K B : OblIds} {ℓ : Layer} {μ : Measure} {b : Nat} {q : List Nat}
    {m : Prog} :
    thKids i K ⊢@{IProp GF} queueVar γs q -∗
      (∀ k, thKids i (K.insert k) -∗ Obl.fuel k ℓ μ -∗ queueVar γs (q ++ [b]) -∗
        wpHartAt γs g h i c (B.insert k) m) -∗
      wpHartAt γs g h i c B (.send b m) := by
  iintro Hk Hq K
  iapply wpHartAt_bill
  iintro Hb
  imod bill_obl_new ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, -, -, -, Hf⟩
  imodintro
  iexists _
  iframe Hb
  iapply wpHartAt_send_acc
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists q
  iframe Hq
  iintro Hq
  imod Hclose
  imodintro
  iapply K $$ Hk Hf Hq

/-- An obligation made under a hart whose children are in an invariant: the invariant stays open
from the moment it supplies the children, around the model update at the smaller mask, until it
is closed with the children that include the new obligation. -/
example (N : Namespace) {c : Idx → Nat} {B : OblIds} {ℓ : Layer} {μ : Measure}
    {m : Prog} :
    inv N (∃ K, thKids i K) ⊢@{IProp GF}
      (∀ k, Wit.layer k ℓ -∗ Obl.fuel k ℓ μ -∗ wpHartAt γs g h i c (B.insert k) m) -∗
      wpHartAt γs g h i c B m := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #HI K
  iapply wpHartAt_bill
  iintro Hb
  imod inv_acc hN $$ HI with ⟨⟨%K, Hk⟩, Hclose⟩
  imod bill_obl_new (E := ⊤ \ ↑N) ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, -, -, Hw, Hf⟩
  imod Hclose $$ [Hk] with -
  · iexists _
    iexact Hk
  imodintro
  iexists _
  iframe Hb
  iapply K $$ Hw Hf

/-- An obligation made under the device joins its bill; discharged, it leaves it. -/
example {c : Idx → Nat} {K B : OblIds} {ℓ : Layer} {μ : Measure} {d : DevProg} :
    thKids i K ⊢@{IProp GF}
      (∀ k, thKids i ((K.insert k).erase k) -∗ Obl.fuel k ℓ μ -∗
        wpDevAt γs g i c ((B.insert k).erase k) d) -∗
      wpDevAt γs g i c B d := by
  iintro Hk K
  iapply wpDevAt_bill
  iintro Hb
  imod bill_obl_new ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, Hkk, Ha, -, Hf⟩
  imod Obl.discharge_leaf ⊤ (.thread i) (K.insert k) k Std.ExtTreeSet.mem_insert_self $$
    Hk Hkk Ha with ⟨Hk, #Hd⟩
  imod bill_erase_discharged $$ Hb Hd with Hb
  imodintro
  iexists _
  iframe Hb
  iapply K $$ Hk Hf

/-- The power thread makes an obligation under the bill of another thread `j`, from `j`'s half of
the record of its bill and its children, in a model update in front of its own weakest
precondition. -/
example {j : ThreadId} {K B : OblIds} {ℓ : Layer} {μ : Measure} :
    billIs j B ⊢@{IProp GF} thKids j K -∗
      (∀ k, billIs j (B.insert k) -∗ thKids j (K.insert k) -∗ Obl.fuel k ℓ μ -∗ wpPower i) -∗
      wpPower i := by
  iintro Hb Hk K
  unfold wpPower
  iapply mupd_lwp
  imod bill_obl_new ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, -, -, -, Hf⟩
  imodintro
  iapply K $$ Hb Hk Hf

end Bill

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.wpHartAt_lift_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_lift_gen

/--
info: 'Lantana.ToyMach.wpDevAt_lift_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_lift_gen

/--
info: 'Lantana.ToyMach.bill_obl_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bill_obl_new

/--
info: 'Lantana.ToyMach.bill_erase_discharged' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bill_erase_discharged

/--
info: 'Lantana.ToyMach.ledgerEntry_dev_step' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ledgerEntry_dev_step

/--
info: 'Lantana.ToyMach.wpHartAt_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_bill

/--
info: 'Lantana.ToyMach.wpHartAt_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_jump

/--
info: 'Lantana.ToyMach.spin_wait_obl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spin_wait_obl

/--
info: 'Lantana.ToyMach.lapPackage_refill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lapPackage_refill

/--
info: 'Lantana.ToyMach.lapPackage_fair_refill' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lapPackage_fair_refill

/--
info: 'Lantana.ToyMach.spin_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spin_exit

/--
info: 'Lantana.ToyMach.hartFair_refresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hartFair_refresh

/--
info: 'Lantana.ToyMach.wpHartAt_store_acc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_store_acc

/--
info: 'Lantana.ToyMach.lapPackage_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lapPackage_fill

/--
info: 'Lantana.ToyMach.lapPackage_fair_fill' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lapPackage_fair_fill

/--
info: 'Lantana.ToyMach.wpHartAt_of_eraOver' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_of_eraOver

/--
info: 'Lantana.ToyMach.wpDevAt_of_eraOver' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_of_eraOver

/--
info: 'Lantana.ToyMach.wpDevAt_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_bill

/--
info: 'Lantana.ToyMach.ledger_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ledger_lookup

/--
info: 'Lantana.ToyMach.ledgerEntry_insert' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ledgerEntry_insert

/--
info: 'Lantana.ToyMach.ledgerEntry_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ledgerEntry_erase

/--
info: 'Lantana.ToyMach.wpDevAt_top_wit_acc' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_top_wit_acc

/--
info: 'Lantana.ToyMach.wpDevAt_pop_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_pop_acc

/--
info: 'Lantana.ToyMach.spin_wait_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spin_wait_gen

/--
info: 'Lantana.ToyMach.ledger_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ledger_acc

/--
info: 'Lantana.ToyMach.ledger_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ledger_append

/--
info: 'Lantana.Obl.fuels_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.fuels_embed

/--
info: 'Lantana.Obl.fuels_large' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.fuels_large

end LantanaTest.ToyMach
