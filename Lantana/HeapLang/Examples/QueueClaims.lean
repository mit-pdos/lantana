/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.QueueEnvelope
public import Lantana.ProgramLogic.Combined.Claims

/-! # The task queue with known claims

The tasks of a queue as claims (`queueClaims`, keyed by `QueueEnvelope.QueueKey`, at the decoder
of the world): the precondition of a claim holds the handle of its queue at the family of the
knowledge (`QueueEnvelope.isClaimQueue`) and what the worker gives the task. What is known at
the rank `r` (`known r`) runs (`known_lwp`), so its family runs with the handle (`runs_known`, by
`QueueEnvelope.runs_of_lwp`). -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.QueueClaims

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open Lantana.HeapLang.Examples.TaskQueue (isTaskQueueOf Runs)
open Lantana.HeapLang.Examples.Task (isTask taskAt lwpFamily)
open scoped Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice
open Lantana.HeapLang.Examples.QueueEnvelope

section Claims
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
  [TicketLockG GF] [QueueG GF] (r : GF.I)

/-- The claims of tasks: at the decoder of the world and at `⊤`, a claim runs its task from the
handle of its queue (for some ghost name) and what the worker gives it. -/
def queueClaims : lwp.Claims Exp Val (IProp GF) GF.Labels QueueKey where
  dec _ := inferInstance
  mask _ := ⊤
  expr c := c.expr
  pre G c i := iprop((∃ γ, isClaimQueue r G c.q γ c.ℓ) ∗ runRes c i)
  post _ c i := retRes c i

theorem queueClaims_pre (G : QueueKey → IProp GF) (c : QueueKey) (i : ThreadId) :
    (queueClaims r).pre G c i = iprop((∃ γ, isClaimQueue r G c.q γ c.ℓ) ∗ runRes c i) :=
  rfl

/-- What is known of the claims of tasks at the rank `r`. -/
abbrev known : QueueKey → IProp GF := (queueClaims r).knownAt r .NotStuck ∅

/-- A claim that is known runs, from the handle of its queue and what the worker gives it. -/
theorem known_lwp (c : QueueKey) (γ : QueueName) (i : ThreadId) :
    known r c ∗ isClaimQueue r (known r) c.q γ c.ℓ ∗ runRes c i ⊢
      lWP c.expr @ i; ⊤ {{ retRes c i }} := by
  refine BIBase.Entails.trans ?_ (wand_elim ((lwp.Claims.knownAt_consistent (A := queueClaims r)
    (b := r) (s := .NotStuck) (J := ∅)).lwp_run (J' := ∅) (r := ⊥) (g := ⊥) (c := c) (i := i)
    (E := ⊤) (Φ := (queueClaims r).post (known r) c i) Std.LawfulSet.subset_refl))
  rw [queueClaims_pre]
  iintro ⟨HK, #IQ, HR⟩
  iframe HK HR
  isplitl
  · iexists γ
    iexact IQ
  · iintro %v Hv
    iexact Hv

/-- **Execution.** The family of what is known runs with the handle of its queue. -/
theorem runs_known (q : Val) (γ : QueueName) (ℓ : Layer) :
    Runs r (taskFamily (known r) q ℓ) q γ ℓ :=
  runs_of_lwp r _ (known_lwp r) q γ ℓ

end Claims

end Lantana.HeapLang.Examples.QueueClaims
