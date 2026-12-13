/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Wait
public import Lantana.ToyMach.Ranks.Invariants
public import Lantana.ToyMach.Ranks.AtWorld

/-! Tests for the mirror of a halted hart: a hart that sends a byte and halts records that it has
halted and hands the record on; the power thread reads a record back against the state
interpretation before its step, and learns that the halted hart's thread is not its own; a
record guarantees the state atom of the pool, which a hart at `halt` hands to the caller; and the
axioms of the mirror's lemmas. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open NoStepIndex (HasRank)
open scoped Lantana.TrProp

section Halted

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}

/-- A hart that sends a byte and halts records that it has halted, and hands the record, with the
queue, to an update; it then loops in place at the empty bill. -/
example {c : Idx → Nat} {b : Nat} {q : List Nat} :
    queueVar γs q ⊢@{IProp GF} (queueVar γs (q ++ [b]) -∗ hartHalted i g h ={⊤}=∗ True) -∗
      wpHartAt γs g h i c ∅ (.send b .halt) := by
  iintro Hq K
  iapply wpHartAt_send_acc
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists q
  iframe Hq
  iintro Hq
  imod Hclose
  imodintro
  iapply wpHartAt_halted
  iintro #Hh
  iapply wpHartAt_fupd
  imod K $$ Hq Hh with -
  imodintro
  iapply wpHartAt_halt

/-- The power thread reads the record of a halted hart back against the state interpretation, in
front of its step: the halted hart's thread is not its own. -/
example {j : ThreadId} :
    hartHalted j g h ⊢@{IProp GF} (⌜j ≠ i⌝ -∗ wpPower i) -∗ wpPower i := by
  iintro #Hh K
  unfold wpPower
  iapply lwp_stateInterp_mupd rfl
  iintro %Kc %n %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  ihave %hj := hartHalted_lookup $$ Hs Hh
  have hne : j ≠ i := by
    rintro rfl
    rw [hi] at hj
    cases hj
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imodintro
  imod Hback
  imodintro
  iframe Hs
  iapply K $$ %hne

/-- A hart at `halt` records that it has halted and hands the caller a resource that guarantees,
as a state atom, that the pool runs the hart at `halt`. -/
example {c : Idx → Nat} :
    (∀ (s : GF.I) (P : IPropAt GF s),
      (P.1 ⊨ₜ TrProp.state fun _ tp => tp[i]? = some (Expr.hart g h .halt)) -∗ P.1 -∗
      wpHartAt γs g h i c ∅ .halt) ⊢@{IProp GF} wpHartAt γs g h i c ∅ .halt := by
  iintro K
  iapply wpHartAt_halted
  iintro #Hh
  iapply K $$ %_ %⟨hartHalted i g h, HasRank.fits⟩ [] Hh
  iapply guar_hartHalted

end Halted

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.wpHartAt_halted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpHartAt_halted

/--
info: 'Lantana.ToyMach.hartHalted_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hartHalted_lookup

/--
info: 'Lantana.ToyMach.guar_hartHalted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guar_hartHalted

/--
info: 'Lantana.ToyMach.HaltedIn.step' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms HaltedIn.step

/--
info: 'Lantana.ToyMach.haltedMirror_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms haltedMirror_step

/--
info: 'Lantana.ToyMach.haltedMirror_record' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms haltedMirror_record

/--
info: 'Lantana.ToyMach.haltedMirror_lookup' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms haltedMirror_lookup

/--
info: 'Lantana.ToyMach.primStep_hart_halt' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms primStep_hart_halt

end LantanaTest.ToyMach
