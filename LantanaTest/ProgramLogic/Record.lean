/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.Record
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of records and guarantees

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, under any bound at any
decoder: every system fits under `⊤`; certificates and bundles have the least rank; a guarantee
applied at a view gives a record at a higher level, and keeps the resources; records combine.
See `Lantana/ProgramLogic/Record.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Record

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open scoped Lantana.TrProp
open LantanaTest.ProgramLogic.TraceCells (Base Entry)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]

/-! ## Systems -/

/-- Under `⊤` every system fits. -/
example (Sys : SysT Base GF Exp State) : FitSys (B := Base) (GF := GF) (Expr := Exp)
    (State := State) ⊤ :=
  ⟨Sys, fun _ _ _ _ h => nomatch h⟩

/-! ## Certificates and bundles -/

/-- A certificate and a bundle have the least rank and are persistent. -/
example (s : Ordinal.{0}) (n : Nat) (τf : Nat → EventCfg Exp State Empty) (e : Entry)
    (l : List (Nat × Entry)) :
    HasRank (iprop(cert s n τf e ∗ bundle s l n τf) : iProp Base GF) Rank.zero :=
  inferInstance

/-- The certificate of an `always` entry at a level above it is its property. -/
example (s : Ordinal.{0}) (n : Nat) (τf : Nat → EventCfg Exp State Empty) (N : Namespace)
    (G : TrProp (EventCfg Exp State Empty)) (hG : G ⟨n, τf⟩) :
    ⊢@{iProp Base GF} cert s n τf (.always 0 N G) := by
  unfold cert
  ipureintro
  exact fun _ => hG

/-! ## Guarantees and records -/

variable [LProgramG Base GF Exp State Empty Val] [Fairness.Assumptions Nat Exp State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}

/-- A guarantee at `s`, applied at a view, gives the record at any level above `s`. -/
example (s t : Ordinal.{0}) (hst : s ≤ t) (P : iProp Base GF)
    (G : TrProp (EventCfg Exp State Empty)) (h : List (HistEntry Exp State Empty)) (n : Nat)
    (σ : State) (tp : ThreadPool Exp) (g : List MEvent) (v : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Nat × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) :
    guarAt β d s P G ∗ historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed ∗ P ⊢
      record β d t G n := by
  iintro ⟨#HG, HI, HM, HP⟩
  iapply record_mono_level hst
  iapply guarAt_elim s P G h n σ tp g v Ω W FW tc crashed $$ HG
  iframe HI HM HP

/-- The guarantee keeps the resources it is applied to. -/
example (s : Ordinal.{0}) (P : iProp Base GF) (G : TrProp (EventCfg Exp State Empty))
    (h : List (HistEntry Exp State Empty)) (n : Nat) (σ : State) (tp : ThreadPool Exp)
    (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Nat × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    guarAt β d s P G ∗ historyInterp h n σ tp ∗ modelInterp g v Ω W FW n tc crashed ∗ P ⊢
      (record β d s G n ∗ record β d s G n) ∗ historyInterp h n σ tp ∗
        modelInterp g v Ω W FW n tc crashed ∗ P := by
  iintro ⟨#HG, HI, HM, HP⟩
  ihave ⟨#R, HI, HM, HP⟩ := guarAt_elim_keep s P G h n σ tp g v Ω W FW tc crashed $$ HG
    [HI HM HP]
  · iframe HI HM HP
  iframe R HI HM HP

/-- Two records at one level are a record of the conjunction, and a record of a property is a
record of any weaker one. -/
example (s : Ordinal.{0}) (G₁ G₂ : TrProp (EventCfg Exp State Empty)) (n : Nat) :
    record β d s G₁ n ∗ record β d s G₂ n ⊢ record β d s G₂ n := by
  iintro ⟨#H₁, #H₂⟩
  ihave #H := record_and (β := β) (d := d) (s := s) G₁ G₂ n $$ [H₁ H₂]
  · isplit
    · iexact H₁
    · iexact H₂
  iapply record_mono (fun _ h => h.2) n $$ H

end LantanaTest.ProgramLogic.Record
