/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Wait

/-! Tests for the bill and its fuel: a hart that owes an obligation and runs three instructions
that move on, paid by the ledger; the secondary that owes an obligation, whose jump into its loop
is paid from its reserve and whose later laps are paid from the witness's package, filled with
`Fair.fuels_add`; a blocked store with a witness of `progress i`, whose credit refills the
reserve; the device's loop head with a reserve and a witness of `arm i`; the two ledger
operations, as model updates in front of a thread's weakest precondition: an obligation made
under a hart from its children, then discharged, which takes it out of the bill, or paid for by
the ledger at the hart's next instruction, or made with the children in an invariant that stays
open, the same for the device, and an obligation made by the power thread under another thread's
bill; and the axioms of the base lemmas, the ledger's operations, the rules that ask fuel and the
wait. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open scoped Lantana.Measure

section Bill

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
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
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists q
  iframe Hq
  iintro - Hq
  imod Hclose
  imodintro
  iapply wpHartAt_reserve_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists r
  iframe Hr
  iintro - Hr
  imod Hclose
  imodintro
  iapply wpHartAt_release_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists _
  iframe Hr
  iintro - Hr
  imod Hclose
  imodintro
  iapply K $$ Hq Hr

/-! ## The reserve pays, and a credit refills it -/

/-- The secondary that owes `k`, at its program, with the stores frozen at `[0, 1]`: the jump
into its loop is paid by a large unit of `k` from its reserve; the witness of `visible i 1` is
allocated at its count, and its package collects a large unit of `k` per credit, which pays the
jump of each later lap. -/
example (N : Namespace) {c : Idx → Nat} {k : OblId} {ℓ : Layer} :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗ Obl.fuels {k} ℵ -∗
      Obl.fuel k ℓ (ℵ * ▽) -∗ (∀ c', wpHartAt γs g .secondary i c' {k} .halt) -∗
      wpHartAt γs g .secondary i c {k} secondaryProg := by
  iintro #Hst #Hres Hf Hp Hhalt
  unfold secondaryProg
  iapply wpHartAt_jump $$ Hf
  inext
  iintro -
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpHartAt_fupd
  imod Fair.fuels_add kw α ∅ k ℓ ℵ $$ Hfu Hp with Hfu
  imodintro
  iapply spin_wait_obl N α rfl $$ Hst Hres Hw Hfu Hhalt

/-- The primary that owes `k`, at its store, with a witness of its progress whose package carries
a large unit of `k`: a blocked store spends the reserve, and the witness's credit buys it back
from the package; the store retries, by induction on the budget. -/
example {kw : FairWitId} {e : Nat} {k : OblId} {ℓ : Layer} (α : Fuel) :
    ∀ (c : Idx → Nat) (l : List Nat), c (.progress i) = e →
      storesHalf γs l ⊢@{IProp GF} Fair.wit kw (.progress i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (ℓ, ℵ)) -∗
        Obl.fuels {k} ℵ -∗
        (∀ c', storesHalf γs (l ++ [1]) -∗ Obl.fuels {k} ℵ -∗
          wpHartAt γs g .primary i c' {k} .halt) -∗
        wpHartAt γs g .primary i c {k} (.store 1 .halt) := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c l he
    iintro Hl #Hw Hfu Hf K
    iapply wpHartAt_store_wit_acc he $$ Hw Hf
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    inext
    iexists l
    iframe Hl
    isplit
    · iintro - Hl Hf
      imod Hclose
      imodintro
      iapply K $$ Hl Hf
    · iintro - Hcr Hl
      imod Hclose
      imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      ihave Hf := fuels_singleton_of_package k ℓ ℵ rfl $$ HP
      imodintro
      iapply IH α₀ hlt c l he $$ Hl Hw Hfu Hf K

/-- The device that owes `k`, at its loop head, with a witness of its arm whose package carries a
unit of `k`: each step pays a unit from the reserve; an idle step's credit buys it back, and the
device reaches its pop arm, by induction on the budget. -/
example {kw : FairWitId} {e : Nat} {k : OblId} {ℓ : Layer} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      (∀ c', wpDevAt γs g i c' {k} .pop) ⊢@{IProp GF} Fair.wit kw (.arm i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (ℓ, 1)) -∗ Obl.fuels {k} 1 -∗
        wpDevAt γs g i c {k} .top := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c he
    iintro Hd #Hw Hfu Hf
    iapply wpDevAt_top_wit_acc he $$ Hw Hf
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    inext
    isplit
    · iintro -
      imod Hclose
      imodintro
      iapply Hd
    · iintro - Hcr
      imod Hclose
      imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      ihave Hf := fuels_singleton_of_package k ℓ 1 rfl $$ HP
      imodintro
      iapply IH α₀ hlt c he $$ Hd Hw Hfu Hf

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
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iexists q
  iframe Hq
  iintro - Hq
  imod Hclose
  imodintro
  iapply K $$ Hk Hf Hq

/-- An obligation made under a hart whose children are in an invariant: the invariant stays open
from the moment it supplies the children, around the model update at the smaller mask, until it
is closed with the children that include the new obligation. -/
example (N : Namespace) {c : Idx → Nat} {B : OblIds} {ℓ : Layer} {μ : Measure} {m : Prog} :
    inv N (∃ K, thKids i K) ⊢@{IProp GF}
      (∀ k, Wit.layer k ℓ -∗ Obl.fuel k ℓ μ -∗ wpHartAt γs g h i c (B.insert k) m) -∗
      wpHartAt γs g h i c B m := by
  have hN : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  iintro #HI K
  iapply wpHartAt_bill
  iintro Hb
  imod inv_acc_timeless hN $$ HI with ⟨⟨%K, Hk⟩, Hclose⟩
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

#print axioms wpHartAt_of_eraOver
#print axioms wpDevAt_of_eraOver
#print axioms wpDevAt_bill
#print axioms ledger_lookup
#print axioms ledgerEntry_insert
#print axioms ledgerEntry_erase
#print axioms wpHartAt_store_wit_acc
#print axioms wpDevAt_top_wit_acc
#print axioms wpDevAt_pop_acc
#print axioms spin_wait_gen
#print axioms ledger_acc
#print axioms ledger_append
#print axioms ledgerEntry_hart_step
#print axioms Obl.fuels_embed
#print axioms Obl.fuels_large

end LantanaTest.ToyMach
