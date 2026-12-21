/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules
public import LantanaTest.ToyMach.Ledger
public import NoStepIndex.ProofMode.Invariants

/-! # Tests of the toy machine's rules for single instructions

Each rule on a two-instruction program, the secondary's loop and the device's loop by
coinduction, and the same loops and the primary's store with the fragments in invariants, through
the forms `_acc` (the events in an invariant whose content is at any rank); a send and a halt at
the closed base of the ledger's tests.
See `docs/toymach.md`, §3.3. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach.Rules

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.ToyMach
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {J : LCallSpec B GF Expr Val}

variable {γs : EraNames} {g : Nat} {h : HartId}

section Rules

variable {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}

/-- A send, then a halt. -/
example (q : List Nat) : queueVar γs q ⊢@{iProp B GF} wpHart β d J γs g h (.send 1 .halt) := by
  iintro Hq
  iapply wpHart_send $$ Hq
  iintro -
  iapply wpHart_halt

/-- A store, then a halt. -/
example (l : List Nat) : storesHalf γs l ⊢@{iProp B GF} wpHart β d J γs g h (.store 1 .halt) := by
  iintro Hl
  iapply wpHart_store $$ Hl
  iintro -
  iapply wpHart_halt

/-- A load, then a halt. -/
example : ⊢@{iProp B GF} wpHart β d J γs g h (.load fun _ => .halt) := by
  iapply wpHart_load
  iintro %l %t %v %_ -
  iapply wpHart_halt

/-- A reserve, then a halt. -/
example (r : Option HartId) :
    resvVar γs r ⊢@{iProp B GF} wpHart β d J γs g h (.reserve .halt) := by
  iintro Hr
  iapply wpHart_reserve $$ Hr
  iintro -
  iapply wpHart_halt

/-- A release, then a halt. -/
example (r : Option HartId) :
    resvVar γs r ⊢@{iProp B GF} wpHart β d J γs g h (.release .halt) := by
  iintro Hr
  iapply wpHart_release $$ Hr
  iintro -
  iapply wpHart_halt

/-- The secondary's loop, with half of the reservation: it jumps into its code, reserves, loads,
releases, and halts once it has read `1` or jumps back, with a jump after each instruction. -/
example : ⊢@{iProp B GF} ∀ r, resvVar γs r -∗ wpHart β d J γs g .secondary secondaryProg := by
  unfold secondaryProg
  iintro %r Hr
  iapply (wpHart_coind (m := fun _ : Option HartId => Prog.jump .spin)
    (I := fun r => resvVar γs r)) $$ [] %r Hr
  iintro !> %gh' %hg #IH %r Hr
  iapply wpHart_jump
  simp only [code]
  iapply wpHart_reserve $$ Hr
  iintro Hr
  iapply wpHart_jump
  simp only [code]
  iapply wpHart_load
  iintro %l %t %v %_ -
  iapply wpHart_jump
  by_cases hv : v = 1
  · rw [ite_eq_left hv]
    simp only [code]
    iapply wpHart_release $$ Hr
    iintro Hr
    iapply wpHart_jump
    simp only [code]
    iapply wpHart_halt
  · rw [ite_eq_right hv]
    simp only [code]
    iapply wpHart_release $$ Hr
    iintro Hr
    iapply IH $$ %none Hr

/-- The device's loop over its two program points, with half of the queue, of the bytes the era
has emitted and of the events so far. -/
example : ⊢@{iProp B GF} ∀ q bs es, queueVar γs q -∗ outVar γs bs -∗ eventsVar es -∗
    wpDev β d J γs g .top := by
  iintro %q %bs %es Hq Hb He
  iapply (wpDev_coind (m := fun _ : List Nat × List Nat × List Event => DevProg.top)
    (I := fun x => iprop(queueVar γs x.1 ∗ outVar γs x.2.1 ∗ eventsVar x.2.2))) $$ []
    %(q, bs, es) [Hq Hb He]
  rotate_left
  · iframe Hq Hb He
  iintro !> %gh' %hg #IH %⟨q, bs, es⟩ ⟨Hq, Hb, He⟩
  iapply wpDev_top
  iintro %m %hm
  rcases hm with rfl | rfl
  · iapply IH $$ %(q, bs, es)
    iframe Hq Hb He
  · iapply wpDev_pop $$ Hq Hb He
    iintro %_ Hq Hb He
    iapply IH $$ %(q.tail, bs ++ q.take 1, es ++ popEvents q)
    iframe Hq Hb He

end Rules

/-! ## With the fragments in invariants -/

/-- The namespace of the tests' invariants. -/
abbrev testN : Namespace := nroot.@"toytest"
/-- The namespace of the invariant of the reservation or the stores. -/
abbrev testResvN : Namespace := testN.@"resv"
/-- The namespace of the invariant of the queue and the bytes. -/
abbrev queueN : Namespace := testN.@"queue"
/-- The namespace of the invariant of the events. -/
abbrev testEventsN : Namespace := testN.@"events"

section Invariants

variable [NativeLabel U] {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF} [ReadsNative D]
  [RankIn 0 β]

/-- The secondary's loop with the reservation in an invariant, opened around the reserve, the load
and the release. -/
example : invP ↑testResvN iprop(∃ r, resvVar γs r) ⊢@{iProp B GF}
    wpHart β (dec D) J γs g .secondary secondaryProg := by
  iintro #Hinv
  unfold secondaryProg
  iapply (wpHart_coind (m := fun _ : Unit => Prog.jump .spin) (I := fun _ => iprop(emp)))
    $$ [] %() []
  rotate_left
  · iempintro
  iintro !> %gh' %hg #IH %_ -
  iapply wpHart_jump
  simp only [code]
  iapply wpHart_reserve_acc
  iinv Hinv with Hr Hclose
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  icases Hr with ⟨%r, Hr⟩
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · iexists _
    iexact Hr
  imodintro
  iapply wpHart_jump
  simp only [code]
  iapply wpHart_load_acc
  iinv Hinv with Hr Hclose
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  iintro %l %t %v %_ -
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · iexact Hr
  imodintro
  iapply wpHart_jump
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
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  icases Hr with ⟨%r, Hr⟩
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose'
  imod Hclose $$ [Hr] with -
  · iexists _
    iexact Hr
  imodintro
  by_cases hv : v = 1
  · rw [ite_eq_left hv]
    iapply wpHart_jump
    simp only [code]
    iapply wpHart_halt
  · rw [ite_eq_right hv]
    iapply IH $$ %()
    iempintro

/-- The primary's store with the stores in an invariant: a blocked store closes the invariant and
retries, by coinduction. -/
example : invP ↑testResvN iprop(∃ l, storesHalf γs l) ⊢@{iProp B GF}
    wpHart β (dec D) J γs g .primary (.store 1 .halt) := by
  iintro #Hinv
  iapply (wpHart_coind (m := fun _ : Unit => Prog.store 1 .halt) (I := fun _ => iprop(emp)))
    $$ [] %() []
  rotate_left
  · iempintro
  iintro !> %gh' %hg #IH %_ -
  iapply wpHart_store_acc
  iinv Hinv with Hl Hclose
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose'
  icases Hl with ⟨%l, Hl⟩
  iexists l
  iframe Hl
  isplit
  · iintro Hl
    imod Hclose'
    imod Hclose $$ [Hl] with -
    · iexists _
      iexact Hl
    imodintro
    iapply wpHart_halt
  · iintro Hl
    imod Hclose'
    imod Hclose $$ [Hl] with -
    · iexists _
      iexact Hl
    imodintro
    iapply IH $$ %()
    iempintro

/-- The device's loop with the queue and the era's bytes in one invariant and the events in
another, whose content `R` is at any rank: the pop opens both. -/
example (R : iProp B GF) {s : Ordinal.{2}} [HasRank R s] [RankIn s β] :
    invP ↑queueN iprop(∃ q bs, queueVar γs q ∗ outVar γs bs) ⊢@{iProp B GF}
      invP ↑testEventsN iprop(∃ es, eventsVar es ∗ R) -∗ wpDev β (dec D) J γs g .top := by
  iintro #HinvQ #HinvE
  iapply (wpDev_coind (m := fun _ : Unit => DevProg.top) (I := fun _ => iprop(emp))) $$ [] %() []
  rotate_left
  · iempintro
  iintro !> %gh' %hg #IH %_ -
  iapply wpDev_top
  iintro %m %hm
  rcases hm with rfl | rfl
  · iapply IH $$ %()
    iempintro
  · iapply wpDev_pop_acc
    iinv HinvQ with HQ Hclose₁
    iinv HinvE with HE Hclose₂
    iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    icases HQ with ⟨%q, %bs, Hq, Hb⟩
    icases HE with ⟨%es, He, HR⟩
    iexists q, bs, es
    iframe Hq Hb He
    iintro %_ Hq Hb He
    imod Hclose
    imod Hclose₂ $$ [He HR] with -
    · iexists _
      iframe He HR
    imod Hclose₁ $$ [Hq Hb] with -
    · iexists _, _
      iframe Hq Hb
    imodintro
    iapply IH $$ %()
    iempintro

end Invariants

/-! ## At a closed base -/

/-- A send, then a halt, at the closed base of the ledger's tests. -/
example {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
    {β : Bound Ordinal.{2}}
    {d : NoStepIndex.Label Ordinal.{2} Ledger.Base GF U → iProp Ledger.Base GF}
    {J : LCallSpec Ledger.Base GF Expr Val} (q : List Nat) :
    queueVar γs q ⊢@{iProp Ledger.Base GF} wpHart β d J γs g h (.send 1 .halt) := by
  iintro Hq
  iapply wpHart_send $$ Hq
  iintro -
  iapply wpHart_halt

end LantanaTest.ToyMach.Rules
