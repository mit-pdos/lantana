-- Cut down: the registry's interpretation, the registration and the tokens (old lines 33–201 and
-- 304–377) are `Lantana/ProgramLogic/Temporal.lean`. What is left: the reads of the model under
-- a model update, which need the laws of `mupdBase` (`Lantana/ProgramLogic/ModelUpdate/Laws.lean`).
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeRules

/-! # Temporal formulas: the registry, `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar`

The registry state and its whole base interpret the temporal layer; its entries hold the
invariants, the guarantees and the records at their levels, and the content of a registered
formula is a label read by the decoder. The temporal formulas are propositions, first-order
handles of registry entries, here at an explicit level and with explicit trace properties; the
forms at the rank of the content are in `Lantana.Trace.Ranks.TemporalFormula`.
See `docs/adequacy.md`, §1.
-/
@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K] [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS]
  [TemporalGS_gen Expr State Event Lv GS]
  [StateInterp_gen Expr State Event PROP] [Fairness.Assumptions Idx Expr State]

/-! ## Reading the model under a model update -/

section Read
variable {E : CoPset} {P : PROP}

section
variable [TemporalInterp_gen Expr State Event PROP]

omit [Level Lv] [Fairness.Assumptions Idx Expr State] in
/-- A model update with fancy updates before and after reading the model, at any view, which it
returns unchanged. -/
theorem mupd_read_fupd :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗ temporalInterp Expr State Event -∗
        |={E,∅}=> ∀ (g : List MEvent) (v : Nat) (Ω : Obligations)
        (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
        (crashed : ThreadId → Prop), modelInterp g v Ω W FW n tc crashed -∗
          modelInterp g v Ω W FW n tc crashed ∗
            |={∅,E}=> historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ P) ⊢
      |={E}=>m P := by
  unfold mupd mupdFancy historyTInterp
  iintro H %h %n %σ %tp ⟨HI, TI⟩
  imod H $$ %h %n %σ %tp HI TI with H
  imodintro
  iapply mupdBase_read
  iintro %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %g %i %Ω %W %FW %tc %crashed MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HP
  iframe HI
  iexact TI

omit [Level Lv] [Fairness.Assumptions Idx Expr State] in
/-- A model update that reads the history and the model, at any view, and updates the
temporal layer. -/
theorem mupd_read :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      historyInterp h n σ tp -∗ temporalInterp Expr State Event -∗
        modelInterp g v Ω W FW n tc crashed -∗ modelInterp g v Ω W FW n tc crashed ∗
          |={E}=> historyInterp h n σ tp ∗ temporalInterp Expr State Event ∗ P) ⊢
      |={E}=>m P := by
  iintro H
  iapply mupd_read_fupd
  iintro %h %n %σ %tp HI TI
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI with ⟨MI, H⟩
  iframe MI
  imod Hclose with -
  iexact H

end

/-- `mupd_read_fupd` at the registry state. -/
theorem mupd_read_reg_fupd :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗ regState -∗
        |={E,∅}=> ∀ (g : List MEvent) (v : Nat) (Ω : Obligations)
        (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
        (crashed : ThreadId → Prop), modelInterp g v Ω W FW n tc crashed -∗
          modelInterp g v Ω W FW n tc crashed ∗ |={∅,E}=> historyInterp h n σ tp ∗ regState ∗ P) ⊢
      |={E}=>m P := by
  have h := mupd_read_fupd (PROP := PROP) (E := E) (P := P)
  rw [temporalInterp_reg] at h
  refine Entails.trans ?_ h
  unfold regStateFull
  iintro H %h %n %σ %tp HI ⟨TI, HB⟩
  imod H $$ %h %n %σ %tp HI TI with H
  imodintro
  iintro %g %i %Ω %W %FW %tc %crashed MI
  icases H $$ %g %i %Ω %W %FW %tc %crashed MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HI TI HB HP

/-- `mupd_read` at the registry state. -/
theorem mupd_read_reg :
    (∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (g : List MEvent) (v : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      historyInterp h n σ tp -∗ regState -∗ modelInterp g v Ω W FW n tc crashed -∗
        modelInterp g v Ω W FW n tc crashed ∗ |={E}=> historyInterp h n σ tp ∗ regState ∗ P) ⊢
      |={E}=>m P := by
  have h := mupd_read (PROP := PROP) (E := E) (P := P)
  rw [temporalInterp_reg] at h
  refine Entails.trans ?_ h
  unfold regStateFull
  iintro H %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI ⟨TI, HB⟩ MI
  icases H $$ %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI with ⟨MI, H⟩
  iframe MI
  imod H with ⟨HI, TI, HP⟩
  imodintro
  iframe HI TI HB HP

end Read

end Lantana
