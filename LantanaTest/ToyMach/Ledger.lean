/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Init
public import Lantana.ProgramLogic.TraceCells

/-! # Tests of the toy's ledger, state interpretation and initial resources

At a closed base with the toy's ghost state and the cells of the model and of the trace layer:
the toy's program parameters are found by instance search and fit at the least rank; the state
interpretation is taken apart after its equation is rewritten; the ledger reads a thread's bill,
gives a thread's entry and takes it back at a new bill, and makes the record of a forked thread;
a halted hart records that it has halted, which the state interpretation reads back and which
guarantees its state atom; the fairness part of a hart's entry is refreshed in front of a step;
the initial element of the toy gives the state interpretation at the initial configuration. See
`Lantana/ToyMach/Ledger.lean` and `Lantana/ToyMach/Init.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach.Ledger

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.ToyMach
open Ordinals (Ordinal)
open scoped Lantana.Measure

/-- The base of the tests: the toy's ghost state, then the cells of the model at the toy's
fairness assumptions and of the trace layer at its language. -/
def Base : Type 2 := ToyR × ModelR Idx × TraceR Expr State Event

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The toy's ghost state in the base. -/
instance Base.toyIn : ToyIn Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Idx Base := by unfold Base; infer_instance

/-- The cells of the trace layer in the base. -/
instance Base.traceIn : TraceIn Expr State Event Base := by unfold Base; infer_instance

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-! ## The program parameters -/

/-- The toy's program parameters at the closed base, found by instance search. -/
example : LProgramG Base GF Expr State Event Val := inferInstance

/-- They fit at the least rank. -/
example : LProgramRank Base GF Expr State Event Val Rank.zero := inferInstance

/-- The state interpretation is the pure facts, the mirrors, the ledger and the mirror of the
halted harts, taken apart once its equation is rewritten. -/
example (σ : State) (es : List Event) (tp : ThreadPool Expr) :
    stateInterp σ es tp ⊢@{iProp Base GF} ledger tp ∗ ⌜StateOk σ es tp⌝ := by
  rw [stateInterp_eq]
  iintro ⟨%h, -, Hl, -⟩
  iframe Hl
  ipureintro
  exact h

/-- The state interpretation, a bill, a record of a halted hart, the fairness part and an entry
of the ledger have the least rank. -/
example (σ : State) (es : List Event) (tp : ThreadPool Expr) (j : ThreadId) (g : Nat)
    (h : HartId) (e : Expr) (D : OblIds) :
    HasRank (iprop(stateInterp σ es tp ∗ billIs j D ∗ hartHalted j g h ∗ hartFair j D ∗
      ledgerEntry j e D) : iProp Base GF) Rank.zero :=
  inferInstance

/-! ## The ledger -/

/-- The ledger reads a thread's bill: the thread is in the pool, and is not the power thread. -/
example {tp : ThreadPool Expr} {j : ThreadId} {D : OblIds} :
    ledger tp ∗ billIs j D ⊢@{iProp Base GF} ⌜∃ e, tp[j]? = some e ∧ e ≠ .power⌝ := by
  iintro ⟨Hl, Hb⟩
  iapply ledger_lookup $$ Hl Hb

/-- A device thread's entry, opened, closes at the bill with one more obligation, from the large
unit of its fuel; the ledger and the thread's half of the record follow. -/
example {tp : ThreadPool Expr} {i : ThreadId} {g : Nat} {m : DevProg} {D : OblIds} {k : OblId}
    {ℓ : Layer} (hi : tp[i]? = some (.dev g m)) :
    ledger tp ∗ billIs i D ∗ (thCarriers i D -∗ thCarriers i (D.insert k)) ∗
        Obl.fuel k ℓ hartLarge ⊢@{iProp Base GF}
      |==> (ledger (tp.set i (.dev g m)) ∗ billIs i (D.insert k)) := by
  iintro ⟨Hl, Hb, HD, Hk⟩
  icases ledger_acc hi $$ Hl Hb with ⟨He, K⟩
  icases ledgerEntry_insert (e := .dev g m) nofun $$ He with ⟨Hc, He⟩
  imod He $$ %k %ℓ [Hc HD] Hk with He
  · iapply HD $$ Hc
  iapply K $$ %_ %_ He

/-- A forked device thread gets its entry at the empty bill, its counts and its half of the
record, from its empty bill in the model. -/
example (tp : ThreadPool Expr) (g : Nat) (m : DevProg) :
    ledger tp ∗ thCarriers tp.length ∅ ⊢@{iProp Base GF}
      |==> (ledger (tp ++ [.dev g m]) ∗ billIs tp.length ∅) := by
  iintro H
  imod ledger_snoc tp (.dev g m) nofun $$ H with ⟨Hl, -, Hb⟩
  imodintro
  iframe Hl Hb

/-! ## The records of the halted harts -/

/-- A hart at `halt` records that it has halted, which the state interpretation reads back. -/
example {σ : State} {es : List Event} {tp : ThreadPool Expr} {i : ThreadId} {g : Nat}
    {h : HartId} (hi : tp[i]? = some (.hart g h .halt)) :
    stateInterp σ es tp ⊢@{iProp Base GF}
      |==> (stateInterp σ es tp ∗ hartHalted i g h ∗ ⌜tp[i]? = some (.hart g h .halt)⌝) := by
  rw [stateInterp_eq]
  iintro ⟨%hS, Hm, Hl, Hh⟩
  imod haltedMirror_record hi $$ Hh with ⟨Hh, #Hr⟩
  ihave %h := haltedMirror_lookup $$ Hh Hr
  imodintro
  iframe Hm Hl Hh Hr
  isplitr
  · ipureintro
    exact hS
  · ipureintro
    exact h

/-- The record of a halted hart guarantees, as a state atom, that the pool runs the hart at
`halt`. -/
example {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
    {d : Label Ordinal.{2} Base GF U → iProp Base GF} {s : Ordinal.{0}} {j : ThreadId} {g : Nat}
    {h : HartId} :
    ⊢ guarAt β d s (hartHalted j g h : iProp Base GF)
      (TrProp.state fun _ tp => tp[j]? = some (Expr.hart g h .halt)) :=
  guarAt_hartHalted

/-! ## The fairness part of a hart's entry -/

/-- In front of a step, the fairness part gets a witness at its count, and is again a fairness
part. -/
example {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
    {d : Label Ordinal.{2} Base GF U → iProp Base GF} (n : Nat) (j : ThreadId) (D : OblIds) :
    hartFair j D ⊢@{iProp Base GF} mupdBase β d n iprop(|==> hartFair j D) := by
  iintro H
  imod hartFair_refresh n j D $$ H with H
  iapply mupdBase_intro
  imod H
  imodintro
  iapply hartFresh_fair $$ H

/-- A new obligation's `hartUnit` joins the fairness part, which an erase then drops again. -/
example (j : ThreadId) (D : OblIds) (k : OblId) (ℓ : Layer) :
    hartFair j D ∗ Obl.fuel k ℓ hartUnit ⊢@{iProp Base GF}
      |==> hartFair j ((D.insert k).erase k) := by
  iintro ⟨H, Hk⟩
  imod hartFair_insert j D k ℓ $$ H Hk with H
  imodintro
  iapply hartFair_erase $$ H

/-! ## The initial resources -/

/-- The initial element of the toy in the base: valid, and its ownership gives the halves of the
mirrors and the authorities of the records. -/
example : ∃ b : Base, ✓ b ∧ ((ownBase b : iProp Base GF) ⊢ powerVar 0 false ∗ powerVar 0 false ∗
    genAuth 0 ∗ eventsVar [] ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth []) :=
  exists_toy_init

/-- The initial element of the toy, the power thread's empty bill and the counts of all
assumptions give the state interpretation at the initial configuration, with the other halves of
the generation and the power bit and of the events. -/
example :
    ownBaseIn toyInit ∗ thCarriers 0 ∅ ∗ Fair.counts (fun _ : Idx => some 0) ⊢@{iProp Base GF}
      |==> (stateInterp initState [] initPool ∗ powerVar 0 false ∗ eventsVar []) := by
  iintro ⟨H, HD, Hc⟩
  icases ownBaseIn_toyInit $$ H with ⟨Hp, Hp', Hg, He, He', Hn, Ha, Hh⟩
  imod stateInterp_init $$ [Hp Hg He Hn Ha Hh HD Hc] with Hs
  · iframe Hp Hg He Hn Ha Hh HD Hc
  imodintro
  iframe Hs Hp' He'

end LantanaTest.ToyMach.Ledger
