/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules

/-! # Tests of the mirror of a halted hart

A hart that sends a byte and halts records that it has halted and hands the record on; the power
thread reads a record back against the state interpretation before its step; a record guarantees
the state atom of the pool, which a hart at `halt` hands to the caller.
See `docs/toymach.md`, §3.1. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach.Halted

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.ToyMach
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val}

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}

/-- A hart that sends a byte and halts records that it has halted, and hands the record, with the
queue, to an update; it then loops in place at the empty bill. -/
example {c : Idx → Nat} {b : Nat} {q : List Nat} :
    queueVar γs q ⊢@{iProp B GF}
      (queueVar γs (q ++ [b]) -∗ hartHalted i g h -∗ fupd β d ⊤ ⊤ iprop(True)) -∗
      wpHartAt β d J γs g h i c ∅ (.send b .halt) := by
  iintro Hq K
  iapply wpHartAt_send_acc
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists q
  iframe Hq
  iintro Hq
  imod Hclose
  imodintro
  iapply wpHartAt_halted
  iintro #Hh
  iapply wpThreadAt_fupd
  imod K $$ Hq Hh with -
  imodintro
  iapply wpHartAt_halt

/-- The power thread reads the record of a halted hart back against the state interpretation, in
front of its step: the halted hart's thread is not its own. -/
example {j : ThreadId} :
    hartHalted j g h ⊢@{iProp B GF} (⌜j ≠ i⌝ -∗ wpPower β d J i) -∗ wpPower β d J i := by
  iintro #Hh K
  unfold wpPower
  iapply glwp_stateInterp_mupd rfl
  iintro %Kc %n %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  ihave %hj := hartHalted_lookup $$ Hs Hh
  have hne : j ≠ i := by
    rintro rfl
    rw [hi] at hj
    cases hj
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imodintro
  imod Hback
  imodintro
  iframe Hs
  iapply K $$ %hne

/-- A hart at `halt` records that it has halted and hands the caller a resource that guarantees,
as a state atom, that the pool runs the hart at `halt`. -/
example {c : Idx → Nat} :
    (∀ (s : Ordinal.{0}) (P : iProp B GF),
      guarAt β d s P (TrProp.state fun _ tp => tp[i]? = some (Expr.hart g h .halt)) -∗ P -∗
      wpHartAt β d J γs g h i c ∅ .halt) ⊢@{iProp B GF} wpHartAt β d J γs g h i c ∅ .halt := by
  iintro K
  iapply wpHartAt_halted
  iintro #Hh
  iapply K $$ %0 %(hartHalted i g h) [] Hh
  iapply guarAt_hartHalted

end LantanaTest.ToyMach.Halted
