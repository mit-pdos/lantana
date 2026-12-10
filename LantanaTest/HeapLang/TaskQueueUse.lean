/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.HandoffClient
public import Lantana.HeapLang.Examples.TaskQueue

/-! A use of the task queue by a client that is not reentrant: the task `set x` of
`HandoffClient` (`HandoffClient.isTask_set`, at the rank `HandoffClient.taskRank`) is put into a
task queue of tasks of that rank. -/

namespace LantanaTest.HeapLang.TaskQueueUse

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Flag (flagTk isFlag)
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock.TicketLockG GF] [FairChoices Idx] [Queue.QueueG GF] [FullDomain GF]

/-- Putting the task `set x`, which discharges the flag's obligation `k`, into a task queue at a
layer `ℓ > 0`. -/
theorem putTask_set : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds)
    (x : Loc) (k : OblId) (ℓf ℓ : Layer) (γ : Queue.QueueName) (ql : Val) (C : List ECtxItem),
    0 < ℓ →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TaskQueue.putTask) v(&ql) v(&Flag.set) #x) ∗
          thKids i G ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗
          ⌜k ∈ K⌝ ∗ Obl.fuel k ℓ.succ.succ 1 ∗ flagTk x k ∗ oblKids k ∅ ∗ isFlag x k ℓf ∗
          TaskQueue.isTaskQueue (HandoffClient.taskRank GF) ql γ ℓ }}}
        hl(v(&TaskQueue.putTask) v(&ql) v(&Flag.set) #x) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} := by
  obtain ⟨μ, hp⟩ := TaskQueue.putTask_spec (GF := GF) (HandoffClient.taskRank GF)
  refine ⟨μ, fun i G p K x k ℓf ℓ γ ql C hℓ => ?_⟩
  iintro %Φ !> ⟨HT, HKi, HG, HF, HK, %hk, Fk, Htk, Hkk, #Hflag, #IQ⟩ HΦ
  iapply hp i G p K {k} γ ℓ ql Flag.set hl_val(#x) C $$ [HT HKi HG HF HK Fk Htk Hkk]
  · iframe HT HKi HG HF HK IQ
    isplitr
    · ipureintro
      intro z hz
      rw [Iris.Std.LawfulSet.mem_singleton] at hz
      subst hz
      exact hk
    isplitl [Fk]
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact Fk
    iapply HandoffClient.isTask_set x k ℓf ℓ hℓ $$ Htk Hkk Hflag
  iexact HΦ

end LantanaTest.HeapLang.TaskQueueUse
