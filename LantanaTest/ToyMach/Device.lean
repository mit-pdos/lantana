/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Device
public import Lantana.ToyMach.Ranks.Invariants
public import Lantana.ToyMach.Ranks.AtWorld

/-! Tests for the device's standing promise: the reading of the device's part of the link; a
snapshot taken after a pop that emits, which guarantees the goal of the promise made at the count
before; half of the queue at the empty queue, which guarantees the goal of any promise of the
device; the power-on on the registry with the events in an invariant, after which the invariant
on what was sent is allocated from the queue and the quarter of the bytes emitted that the
power-on hands out, and the device's weakest precondition is given at its thread id, the counts
zero and its promise in its bill, by `dev_spec_era`; and the axioms. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana Lantana.ToyMach
open NoStepIndex (HasRank)
open scoped Lantana.Measure Lantana.TrProp

/-- The namespace of the invariant of the events in the tests of the device. -/
def devEventsN : Namespace := nroot.@"toyDevTest"

theorem devEventsN_subset : (↑devEventsN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

section Device

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]

variable {g : Nat}

/-! ## The guarantees -/

/-- The device's part of the link reads, against the state interpretation, that while the era is
live a promise `devPops` of the bytes it has emitted is registered. -/
example (tags : OblMap Promise) (σ : State) (es : List Event) (tp : ThreadPool Expr) :
    stateInterp σ es tp ∗ devLink g tags ⊢@{IProp GF}
      ⌜σ.Live g → ∃ k, get? tags k = some (Promise.devPops (openBytes es).length)⌝ :=
  devLink_fact

/-- The quarter of the bytes emitted after a pop that emits `b` gives a snapshot, which with the
era's names guarantees the goal of the promise made at the count before the pop. -/
example (γs : EraNames) (bs : List Nat) (b : Nat) :
    eraName g γs ⊢@{IProp GF} outShare γs (1 : Qp).half.half (bs ++ [b]) -∗
      outShare γs (1 : Qp).half.half (bs ++ [b]) ∗
        ∃ (s : GF.I) (R : IPropAt GF s),
          (R.1 ⊨ₜ (eraSpec g : CrashRegistry.Spec Expr State Event GF Promise _).goal
            (.devPops bs.length)) ∗ R.1 := by
  iintro #Hn Ho
  ihave #Hs := outShare_snap _ _ _ $$ Ho
  iframe Ho
  iexists _, ⟨iprop(eraName g γs ∗ outSnap γs (bs ++ [b])), HasRank.fits⟩
  isplitr
  · iapply guar_outSnap_devPops
    simp
  · dsimp only
    iframe Hn Hs

/-- Half of the queue at the empty queue, with the era's names, guarantees the goal of every
promise of the device. -/
example (γs : EraNames) (m : Nat) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ queueVar γs []) ⊨ₜ
      (eraSpec g : CrashRegistry.Spec Expr State Event GF Promise _).goal (.devPops m) :=
  guar_queueVar_devPops

/-! ## The device from the power-on -/

/-- The power-on on the registry, with the device's reserve `deviceReserve`, the events in an
invariant and the global formula assumed, and the harts' and the power thread's weakest
preconditions assumed: after the step, the invariant on what was sent is allocated from the queue
at the reset machine and the quarter of the bytes emitted that the power-on hands out, and the
device runs at its thread id from the counts zero with its promise in its bill. -/
example (i : ThreadId) (μ₁ μ₂ : Measure) :
    inv devEventsN iprop(∃ es, eventsVar es) ⊢@{IProp GF} toyAlways -∗ powerVar g false -∗
      (∀ γs γr k₁, eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ -∗
        wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg) -∗
      (∀ γs γr k₂, eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ -∗
        wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg) -∗
      (∀ γr, powerVar g true -∗ CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
        wpPower i) -∗
      wpPower i := by
  have hN := devEventsN_subset
  iintro #Hinv #Ht Hp Hw₁ Hw₂ Hw
  iapply wpPower_on_era i g μ₁ μ₂ deviceReserve $$ Hp
  iintro %es %_ He
  iinv Hinv with HE Hclose₁
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  icases HE with ⟨%es₀, He'⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imodintro
  iframe He
  iintro %γs %γr %k₁ %k₂ %k₃ #Hera Hμ Ho Hp #R Hm Hp₁ Hp₂ Hp₃
  rw [eraMirror_reset]
  icases Hμ with ⟨-, -, Hq⟩
  imod sentVar_alloc with ⟨%γ, Hsent, -⟩
  imod inv_alloc (sendN.@g) ∅ (sendContent γs γ) $$ [Hq Ho Hsent] with #Hs
  · iunfold sendContent
    iexists [], [], []
    iframe Hq Ho Hsent
    ipureintro
    exact ⟨rfl, List.nil_prefix⟩
  ihave #Hs : sendInv g γs γ $$ [Hs]
  · iunfold sendInv
    iexact Hs
  imod Hclose
  imod Hclose₁ $$ [He'] with -
  · iexists _
    iexact He'
  imodintro
  isplitl [Hw₁ Hp₁]
  · iapply Hw₁ $$ Hp₁
  isplitl [Hw₂ Hp₂]
  · iapply Hw₂ $$ Hp₂
  isplitl [Hp₃]
  · iapply dev_spec_era (PROP := IProp GF) $$ R Hs Ht Hp₃
  · iapply Hw $$ Hp Hm

end Device

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.dev_spec_era' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dev_spec_era

/--
info: 'Lantana.ToyMach.dev_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dev_loop

/--
info: 'Lantana.ToyMach.wpDevAt_pop_acc_mupd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_pop_acc_mupd

/--
info: 'Lantana.ToyMach.dev_top_wit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dev_top_wit

/--
info: 'Lantana.ToyMach.guar_outSnap_devPops' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_outSnap_devPops

/--
info: 'Lantana.ToyMach.guar_queueVar_devPops' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_queueVar_devPops

/--
info: 'Lantana.ToyMach.devLink_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms devLink_fact

/--
info: 'Lantana.ToyMach.secLink_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secLink_fact

/--
info: 'Lantana.ToyMach.eraSpec_link_insert_devPops' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eraSpec_link_insert_devPops

/--
info: 'Lantana.ToyMach.eraSpec_link_delete_secHalts' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eraSpec_link_delete_secHalts

/--
info: 'Lantana.ToyMach.wpDevAt_isEra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpDevAt_isEra

end LantanaTest.ToyMach
