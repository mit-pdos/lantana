/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Flag
public import Lantana.HeapLang.Examples.TaskQueue

/-! # Tests of the task queue with a client that is not reentrant

The task `set x` holds in any family that contains the plain judgment once the flag is in its
context; it is stored by `imodintro` from the flag's resources and put by `putTask_spec` into any
queue whose family contains the plain judgment, among them a queue whose tasks are client code
against it.
See `Lantana/HeapLang/Examples/TaskQueue.lean`. -/

namespace LantanaTest.HeapLang.Examples.TaskQueue

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Flag (flagTk isFlag)
open Lantana.HeapLang.Examples.Task (lwpFamily taskAt)
open scoped Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-- The rank of the queue's tasks: that of `isFlag`. -/
abbrev taskRank (GF : WorldSig) : GF.I := Rank.succ (Rank.succ Rank.zero)

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock.TicketLockG GF] [FairChoices Idx] [Queue.QueueG GF]

omit [TicketLock.TicketLockG GF] [Queue.QueueG GF] in
/-- The task `set x` at layer `0`, in a family that contains the plain judgment: with the flag's
token, the flag's obligation `k` without children and the flag, it discharges `k`. -/
theorem taskAt_set : ∃ μ : Measure, ∀ (X : lwp.Hyp Exp Val GF), lwpFamily ≤ X →
    ∀ (x : Loc) (k : OblId) (ℓf : Layer),
    flagTk x k ∗ oblKids k ∅ ∗ isFlag x k ℓf ⊢ taskAt X 0 μ Flag.set hl_val(#x) {k} := by
  obtain ⟨μfs, hfs⟩ := Flag.set_spec (GF := GF)
  refine ⟨μfs, fun X hX x k ℓf => ?_⟩
  unfold taskAt
  iintro ⟨Htk, Hkk, #Hflag⟩ %i %G %p %K %C ⟨HT, HKi, HG, HF, HK, %hK⟩
  iapply (NoStepIndex.Lattice.pi_le_iff_entails.1 hX _)
  iapply hfs i x G p K k ℓf C $$ [HT HG HF HK Hkk Htk]
  · iframe HT HG HF HK Hkk Htk Hflag
    ipureintro
    exact hK _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
  iintro ⟨HT, HG, HK, -⟩
  iframe HT HKi HG
  iapply Par.kids_congr _ $$ HK
  intro z
  simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_diff_iff,
    Iris.Std.LawfulSet.mem_singleton]
  grind

/-- Putting the task `set x`, which discharges the flag's obligation `k`, into a task queue at a
layer `ℓ > 0` whose family contains the plain judgment. -/
theorem putTask_set : ∃ μ : Measure, ∀ (X : lwp.Hyp Exp Val GF), lwpFamily ≤ X →
    ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds) (x : Loc) (k : OblId) (ℓf ℓ : Layer)
    (γ : Queue.QueueName) (ql : Val) (C : List ECtxItem), 0 < ℓ →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TaskQueue.putTask) v(&ql) v(&Flag.set) #x) ∗
          thKids i G ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗
          ⌜k ∈ K⌝ ∗ Obl.fuel k ℓ.succ.succ 1 ∗ flagTk x k ∗ oblKids k ∅ ∗ isFlag x k ℓf ∗
          TaskQueue.isTaskQueueOf (taskRank GF) X ql γ ℓ }}}
        hl(v(&TaskQueue.putTask) v(&ql) v(&Flag.set) #x) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} := by
  obtain ⟨μ, hp⟩ := TaskQueue.putTask_spec (GF := GF) (taskRank GF)
  obtain ⟨μs, hs⟩ := taskAt_set (GF := GF)
  refine ⟨μ, fun X hX i G p K x k ℓf ℓ γ ql C hℓ => ?_⟩
  iintro %Φ !> ⟨HT, HKi, HG, HF, HK, %hk, Fk, Htk, Hkk, #Hflag, #IQ⟩ HΦ
  iapply hp X i G p K {k} γ ℓ ql Flag.set hl_val(#x) C $$ [HT HKi HG HF HK Fk Htk Hkk]
  · dsimp only [TaskQueue.putPre]
    iframe HT HKi HG HF HK IQ
    isplitr
    · ipureintro
      intro z hz
      rw [Iris.Std.LawfulSet.mem_singleton] at hz
      subst hz
      exact hk
    isplitl [Fk]
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact Fk
    unfold Task.isTask
    iexists 0
    isplitr
    · ipureintro
      exact hℓ
    iexists μs
    iclear IQ
    imodintro
    iapply hs X hX x k ℓf
    iframe Htk Hkk Hflag
  iexact HΦ

/-- The tasks of a queue that are client code against it include the plain judgment. -/
theorem lwpFamily_le_taskQ (ql : Val) (ℓ : Layer) :
    lwpFamily ≤ TaskQueue.taskQ (GF := GF) (taskRank GF) ql ℓ :=
  NoStepIndex.Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ => lwp_of_empty

end LantanaTest.HeapLang.Examples.TaskQueue
