/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Wait
public import Lantana.ToyMach.Ranks.Invariants
public import Lantana.ToyMach.Ranks.AtWorld

/-! Tests for the rules at exact counts and the wait on a fairness witness: the counts after a
load; a load with a witness of the oldest store, which is always granted; the primary's store,
which retries at the same counts while blocked, by coinduction; the device's loop head with a
witness of its arm, which reaches the pop arm by induction on the witness's budget; the
secondary's program from the fork, at the counts zero, with the stores frozen at `[0, 1]`; and
the axioms of the base lemmas at exact counts, the rules and the wait. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach

/-! ## The counts after a load -/

/-- A load that reads store `0` grants `visible i 0` and refuses `visible i 1`. -/
example (i : ThreadId) :
    loadCounts i 0 (fun _ => 0) (.visible i 0) = 1 ∧
      loadCounts i 0 (fun _ => 0) (.visible i 1) = 0 :=
  ⟨loadCounts_visible_of_le (Nat.le_refl 0), loadCounts_visible_of_lt Nat.zero_lt_one⟩

section Rules

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}

/-- A load with a witness of the oldest store, which every load grants: the stale branch is
empty. -/
example {c : Idx → Nat} {kw : FairWitId} :
    storesSnap γs [0] ⊢@{IProp GF} Fair.wit kw (.visible i 0) (c (.visible i 0)) -∗
      wpHartAt γs g h i c ∅ (.load fun _ => .halt) := by
  iintro #Hsn #Hw
  iapply wpHartAt_load_wit_acc rfl (by decide : 0 < [0].length) $$ Hsn Hw
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iintro %l %t' %v %_ - Hout
  icases Hout with (%_ | ⟨%ht, -⟩)
  · imod Hclose
    imodintro
    iapply wpHartAt_of_wpHart
    iapply wpHart_halt
  · exact absurd ht (Nat.not_lt_zero t')

/-- The primary's store with half of the stores: a blocked store stays at the store at the same
counts and retries, by coinduction. -/
example {c : Idx → Nat} {l : List Nat} :
    storesHalf γs l ⊢@{IProp GF} wpHartAt γs g .primary i c ∅ (.store 1 .halt) := by
  iintro Hl
  iapply (wpHartAt_coind (c := fun _ : Unit => c) (B := fun _ => ∅)
    (m := fun _ => Prog.store 1 .halt) (I := fun _ => storesHalf γs l)) $$ [] %() Hl
  iintro !> %gh' %hg #IH %_ Hl
  iapply wpHartAt_store_acc
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists l
  iframe Hl
  isplit
  · iintro -
    imod Hclose
    imodintro
    iapply wpHartAt_of_wpHart
    iapply wpHart_halt
  · iintro Hl
    imod Hclose
    imodintro
    iapply IH $$ %() Hl

/-- The device's loop head with a witness of its arm: an idle step spends the witness's credit on
its package, and the device reaches its pop arm, by induction on the budget. -/
example {kw : FairWitId} {e : Nat} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      wpDev γs g .pop ⊢@{IProp GF} Fair.wit kw (.arm i) e -∗ Fair.fuels kw α ∅ -∗
        wpDevAt γs g i c ∅ .top := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c he
    iintro Hd #Hw Hfu
    iapply wpDevAt_top_wit_acc he $$ Hw []
    · iapply Obl.fuels_empty
    iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplit
    · iintro -
      imod Hclose
      imodintro
      iapply wpDevAt_of_wpDev $$ Hd
    · iintro Hcr
      imod Hclose
      imod Fair.fuels_decr kw α ∅ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, -⟩
      imodintro
      iapply IH α₀ hlt c he $$ Hd Hw Hfu

/-- The secondary's program from the fork, at the counts zero, with the stores of its era frozen
at `[0, 1]` and the reservation in the era's formula: it jumps into its loop and waits for the
flag on a witness allocated at its count. -/
example (N : Namespace) :
    inv N (storesHalf γs [0, 1]) ⊢@{IProp GF} resvAlways g γs -∗
      wpHartAt γs g .secondary i (fun _ => 0) ∅ secondaryProg := by
  iintro #Hst #Hres
  unfold secondaryProg
  iapply wpHartAt_jump $$ []
  · iapply Obl.fuels_empty
  iapply spin_wait_alloc N $$ Hst Hres

end Rules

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
info: 'Lantana.ToyMach.wpHartAt_wit_alloc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_wit_alloc

/--
info: 'Lantana.ToyMach.wpHartAt_load_wit_acc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_load_wit_acc

/--
info: 'Lantana.ToyMach.wpHartAt_store_acc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_store_acc

/--
info: 'Lantana.ToyMach.wpDevAt_top_wit_acc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_top_wit_acc

/--
info: 'Lantana.ToyMach.spin_wait' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spin_wait

/--
info: 'Lantana.ToyMach.spin_wait_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spin_wait_alloc

/--
info: 'Lantana.ToyMach.wpDevAt_wit_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_wit_alloc

/--
info: 'Lantana.ToyMach.wpHartAt_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_lift

/--
info: 'Lantana.ToyMach.wpHartAt_send_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_send_acc

/--
info: 'Lantana.ToyMach.wpHartAt_reserve_acc' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_reserve_acc

/--
info: 'Lantana.ToyMach.wpHartAt_release_acc' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_release_acc

/--
info: 'Lantana.ToyMach.wpHartAt_jump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_jump

/--
info: 'Lantana.ToyMach.wpHartAt_reserve_resvAlways' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_reserve_resvAlways

/--
info: 'Lantana.ToyMach.wpHartAt_release_resvAlways' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_release_resvAlways

/--
info: 'Lantana.Fair.countsOn_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.countsOn_false

/--
info: 'Lantana.Fair.countsOn_outcome_drop' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.countsOn_outcome_drop

/--
info: 'Lantana.Fair.wit_alloc_of_countsOn' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.wit_alloc_of_countsOn

end LantanaTest.ToyMach
