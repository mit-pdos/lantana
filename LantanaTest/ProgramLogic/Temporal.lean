/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.Temporal
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the temporal interpretation and the tokens

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, under any bound at any
decoder: an `always` entry interpreted from an invariant at a label and the guarantee of what the
decoder reads there, and registered in the registry state; a record entry interpreted as its
record; the state interpretation out of the threaded interpretation and back; the tokens
unfolded, their ranks found, an until split into halves, and a fulfilled until kept.
See `Lantana/ProgramLogic/Temporal.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Temporal

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open LantanaTest.ProgramLogic.TraceCells (Base Entry)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]

/-! ## The registry -/

section Registry

variable [LProgramG Base GF Exp State Empty Val] [Fairness.Assumptions Nat Exp State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}

/-- An invariant at a label under the bound and the guarantee of what the decoder reads there
are registered as an `always` entry at the current position. -/
example (s : Ordinal.{0}) (N : Namespace) (c : Label Ordinal.{2} Base GF U) [RankIn c.1 β]
    (G : TrProp (EventCfg Exp State Empty)) (h : List (HistEntry Exp State Empty)) (n : Nat)
    (σ : State) (tp : ThreadPool Exp) :
    regStateFull β d ∗ historyInterp h n σ tp ∗ invAt ↑N c.1 c.2 ∗ guarAt β d s (d c) G ⊢
      |==> (historyInterp h n σ tp ∗ regStateFull β d ∗ ∃ j, regIdx j n (.always s N G)) := by
  iintro ⟨Hs, HI, #Hinv, #HG⟩
  iapply regStateFull_register (.always s N G) h n σ tp $$ Hs [] HI
  iintro %st -
  iapply regEntryInterp_always_intro n s N c G
  iframe Hinv HG

/-- A record entry is interpreted as its record. -/
example (p : Nat) (s : Ordinal.{0}) (G : TrProp (EventCfg Exp State Empty)) :
    regEntryInterp β d p (.record s G) ⊣⊢ record β d s G p := by
  unfold regEntryInterp
  exact .rfl

/-- The threaded interpretation hands out the state interpretation and takes it back. -/
example (h : List (HistEntry Exp State Empty)) (n : Nat) (σ : State) (tp : ThreadPool Exp) :
    historyTInterp β d h n σ tp ⊢ historyTInterp β d h n σ tp := by
  iintro H
  icases historyTInterp_acc h n σ tp $$ H with ⟨Hs, Hback⟩
  iapply Hback $$ Hs

end Registry

/-! ## The tokens -/

/-- An `always` token holds its invariant, and has the rank above its label. -/
example (s : Ordinal.{0}) (N : Namespace) (c : Label Ordinal.{2} Base GF U)
    (G : TrProp (EventCfg Exp State Empty)) :
    alwaysIGuarAt s N c G ⊢ alwaysIGuarAt s N c G ∗ invAt ↑N c.1 c.2 := by
  iintro #H
  iframe H
  rw [alwaysIGuarAt_unfold]
  icases H with ⟨%j, %j', %p, %st, -, -, -, HI⟩
  iexact HI

example (s : Ordinal.{0}) (N : Namespace) (c : Label Ordinal.{2} Base GF U)
    (G : TrProp (EventCfg Exp State Empty)) :
    HasRank (alwaysIGuarAt s N c G) (Rank.succ c.1) :=
  inferInstance

/-- An until splits into halves of its fraction, each with the persistent part. -/
example (s : Ordinal.{0}) (N : Namespace) (k : OblId) (c : Label Ordinal.{2} Base GF U)
    (G₁ G₂ : TrProp (EventCfg Exp State Empty)) :
    untilIGuar s N k 1 c G₁ G₂ ⊢
      untilIGuar s N k (Qp.half 1) c G₁ G₂ ∗ untilIGuar s N k (Qp.half 1) c G₁ G₂ := by
  have e := (untilIGuar_fractional s N k c G₁ G₂).fractional (Qp.half 1) (Qp.half 1)
  rw [Qp.half_add_half] at e
  exact e.1

/-- An until gives the existence of its obligation and its invariant, and has the rank above
its label. -/
example (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (c : Label Ordinal.{2} Base GF U)
    (G₁ G₂ : TrProp (EventCfg Exp State Empty)) :
    untilIGuar s N k q c G₁ G₂ ⊢ OSat.elem k ∗ invAt ↑N c.1 c.2 := by
  rw [untilIGuar_unfold]
  iintro ⟨-, #U⟩
  iapply untilIGuarPers_inv $$ U

example (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (c : Label Ordinal.{2} Base GF U)
    (G₁ G₂ : TrProp (EventCfg Exp State Empty)) :
    HasRank (untilIGuar s N k q c G₁ G₂) (Rank.succ c.1) :=
  inferInstance

/-- A fulfilled until with a persistent right formula is persistent, and has its rank. -/
example (k : OblId) (Q : iProp Base GF) [Persistent Q] [HasRank Q Rank.zero] :
    untilIDoneGuar k Q ⊢ untilIDoneGuar k Q ∗ Q := by
  iintro #H
  iframe H
  rw [untilIDoneGuar_unfold]
  icases H with ⟨HQ, -⟩
  iexact HQ

example (k : OblId) (Q : iProp Base GF) [HasRank Q Rank.zero] :
    HasRank (untilIDoneGuar k Q) Rank.zero :=
  inferInstance

end LantanaTest.ProgramLogic.Temporal
