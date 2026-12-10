/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Flag
public import Lantana.HeapLang.Examples.TaskQueue

/-! A use of the task queue by a client that is not reentrant: the task `set x`, whose triple is
closed once the flag is in its resource (`taskAt_set`), is in the class of every task queue of
rank two, the rank of `isFlag` (`Task.taskClass_of_closed`), and is put by `putTask_spec`. -/

namespace LantanaTest.HeapLang.TaskQueueUse

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Flag (flagTk isFlag)
open Lantana.HeapLang.Examples.Task (taskAt)
open scoped Lantana.Measure Ordinals.Ordinal

/-- The rank of the queue's tasks: that of `isFlag`. -/
abbrev taskRank (GF : WorldSig) : GF.I := Rank.succ (Rank.succ Rank.zero)

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock.TicketLockG GF] [FairChoices Idx] [Queue.QueueG GF] [FullDomain GF]

omit [TicketLock.TicketLockG GF] [Queue.QueueG GF] in
/-- The task `set x` at layer `0`, with the flag's token, the flag's obligation `k` without
children and the flag in its resource, discharges `k`. -/
theorem taskAt_set : ∃ μ : Measure, ∀ (x : Loc) (k : OblId) (ℓf : Layer),
    ⊢@{IProp GF} taskAt 0 μ iprop(flagTk x k ∗ oblKids k ∅ ∗ isFlag x k ℓf) Flag.set hl_val(#x)
      {k} := by
  obtain ⟨μfs, hfs⟩ := Flag.set_spec (GF := GF)
  refine ⟨μfs, fun x k ℓf => ?_⟩
  unfold taskAt
  iintro %i %G %p %K %C %Φ !> ⟨HT, HKi, HG, HF, HK, %hK, Htk, Hkk, #Hflag⟩ HΦ
  iapply hfs i x G p K k ℓf C $$ [HT HG HF HK Hkk Htk]
  · iframe HT HG HF HK Hkk Htk Hflag
    ipureintro
    exact hK _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
  iintro ⟨HT, HG, HK, -⟩
  iapply HΦ
  iframe HT HKi HG
  iapply Par.kids_congr _ $$ HK
  intro z
  simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_diff_iff,
    Iris.Std.LawfulSet.mem_singleton]
  grind

/-- Putting the task `set x`, which discharges the flag's obligation `k`, into a task queue at a
layer `ℓ > 0`. -/
theorem putTask_set : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds)
    (x : Loc) (k : OblId) (ℓf ℓ : Layer) (γ : Queue.QueueName) (ql : Val) (C : List ECtxItem),
    0 < ℓ →
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TaskQueue.putTask) v(&ql) v(&Flag.set) #x) ∗
          thKids i G ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗
          ⌜k ∈ K⌝ ∗ Obl.fuel k ℓ.succ.succ 1 ∗ flagTk x k ∗ oblKids k ∅ ∗ isFlag x k ℓf ∗
          TaskQueue.isTaskQueue (taskRank GF) ql γ ℓ }}}
        hl(v(&TaskQueue.putTask) v(&ql) v(&Flag.set) #x) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} := by
  obtain ⟨μ, hp⟩ := TaskQueue.putTask_spec (GF := GF) (taskRank GF)
  obtain ⟨μs, hs⟩ := taskAt_set (GF := GF)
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
    unfold Task.isTaskOf
    iexists 0, iprop(flagTk x k ∗ oblKids k ∅ ∗ isFlag x k ℓf)
    iframe Htk Hkk Hflag
    ipureintro
    exact ⟨hℓ, Task.taskClass_of_closed _ (HasRank.fits_of_le (Rank.le_of_eq rfl))
      ⟨μs, hs x k ℓf⟩⟩
  iexact HΦ

end LantanaTest.HeapLang.TaskQueueUse
