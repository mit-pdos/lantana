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

/-- The tasks of a queue that are client code against it include the plain judgment. -/
theorem lwpFamily_le_taskQ (ql : Val) (ℓ : Layer) :
    lwpFamily ≤ TaskQueue.taskQ (GF := GF) (taskRank GF) ql ℓ :=
  NoStepIndex.Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ => lwp_of_empty

end LantanaTest.HeapLang.Examples.TaskQueue
