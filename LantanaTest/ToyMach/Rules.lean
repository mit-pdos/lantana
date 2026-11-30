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
stores in one, the device's loop with the queue and the era's bytes in one invariant and the
events in another whose content is not timeless; and the power-on, after which an `alwaysI` is
registered and its record stored in an invariant opened before the step. -/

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

/-! ## With the fragments in invariants -/

/-- The namespaces of the tests' invariants. -/
def testN : Namespace := nroot.@"toytest"
def resvN : Namespace := testN.@"resv"
def queueN : Namespace := testN.@"queue"
def eventsN : Namespace := testN.@"events"
def recordN : Namespace := testN.@"record"

theorem subset_top (N : Namespace) : (↑N : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

theorem eventsN_subset : (↑eventsN : CoPset) ⊆ ⊤ \ ↑queueN := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint testN (by decide : "events" ≠ "queue") p ⟨hp, h'⟩

theorem recordN_subset : (↑recordN : CoPset) ⊆ ⊤ \ ↑eventsN := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩
  exact ndot_ne_disjoint testN (by decide : "record" ≠ "events") p ⟨hp, h'⟩

section Invariants

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

variable {γs : EraNames} {g : Nat} {h : HartId}

/-- The secondary's loop with the reservation in an invariant, opened around the reserve, the load
and the release. -/
example : inv resvN iprop(∃ r, resvVar γs r) ⊢@{IProp GF}
    wpHart γs g .secondary secondaryProg := by
  have hN := subset_top resvN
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
    iapply wpHart_halt
  · rw [ite_eq_right hv]
    iexact IH

/-- The primary's store with the stores in an invariant: a blocked store closes the invariant and
retries, by Löb induction. -/
example : inv resvN iprop(∃ l, storesHalf γs l) ⊢@{IProp GF}
    wpHart γs g .primary (.store 1 .halt) := by
  have hN := subset_top resvN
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
      inv eventsN iprop(∃ es, eventsVar es ∗ R) -∗ wpDev γs g .top := by
  have hN := subset_top queueN
  have hN' := eventsN_subset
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

/-- The power-on with the events in an invariant and another invariant opened before the step:
after the step, at the empty mask, the caller registers `P` as an `alwaysI`, stores its record in
that invariant, and closes both. -/
example (i : ThreadId) (M : Namespace) (P : IProp GF) :
    inv eventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF}
      inv recordN iprop(emp ∨ alwaysI M P) -∗ ▷ P -∗ powerVar g false -∗
      (∀ γs, isEra g γs -∗ eraInv g -∗ eraMirror γs MState.reset -∗ outVar γs [] -∗
        powerVar g true -∗ alwaysI M P -∗ wpHart γs g .primary primaryProg ∗
          wpHart γs g .secondary secondaryProg ∗ wpDev γs g .top ∗ wpPower i) -∗
      wpPower i := by
  have hN := subset_top eventsN
  have hN' := recordN_subset
  iintro #HinvE #HinvR HP Hp Hk
  iapply wpPower_on $$ Hp
  iintro %es %_ He
  iinv HinvE with HE Hclose₁
  iinv HinvR with - Hclose₂
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  inext
  iintro -
  icases HE with ⟨%es₀, He'⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imodintro
  iframe He
  iintro %γs #Hera #Hinv Hμ Ho Hp
  imod alwaysI_alloc (E := ∅) (N := M) $$ [HP] with #HA
  · inext
    iexact HP
  imod Hclose
  imod Hclose₂ $$ [] with -
  · inext
    iright
    iexact HA
  imod Hclose₁ $$ [He'] with -
  · inext
    iexists _
    iexact He'
  imodintro
  iapply Hk $$ %γs Hera Hinv Hμ Ho Hp HA

end Invariants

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
#print axioms wpPower_on_fupd
#print axioms wpHart_send_acc
#print axioms wpHart_store_acc
#print axioms wpHart_load_acc
#print axioms wpHart_reserve_acc
#print axioms wpHart_release_acc
#print axioms wpDev_top_acc
#print axioms wpDev_pop_acc

end LantanaTest.ToyMach
