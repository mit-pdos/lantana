/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ghost.Lib.MonoNat
public import Lantana.HeapLang.Examples.Lib
public import Lantana.HeapLang.Examples.Cameras
public import Lantana.BaseLogic.Ranks.ClosedWorld
public import Lantana.BaseLogic.LockLevel
public import Lantana.BaseLogic.Ranks
public import Lantana.HeapLang.Examples.TicketLock
public import Lantana.HeapLang.Examples.TicketLock2
public import Lantana.HeapLang.Examples.TicketLockMono
public import Lantana.HeapLang.Examples.Queue
public import Lantana.HeapLang.Examples.Handoff

/-! # A closed world for the examples

`ExFairGF Idx` (`ExGF` at `Empty`) is the closed world (`WorldSig.closed`) of the cameras
`exG Idx` of `Lantana/HeapLang/Examples/Cameras.lean`: those of the obligation model with
fairness assumptions indexed by `Idx` (slots 0–11), the registry and the history of HeapLang
(12–13), HeapLang's heap and thread map (14–17), and those of the examples (20–22: handoff and
paradox; 40–42: ticket locks; 50–55: the queue and the ticket lock). The instances of `exG Idx`
are found at the closed world, among them `TemporalGpreS Idx Exp State Empty (ExFairGF Idx)` and
`HeapStateGpreS (ExFairGF Idx)` (the class at a world); the classes of the examples are given
here. An example adds a camera by a slot of `exG` with its instance in `Cameras.lean`, or by an
instance of its class at the end of this file.
-/

@[expose] public noncomputable section

universe u

namespace Lantana.WorldSig.closedWith

universe v

/-- The cameras of HeapLang's ghost state at a closed world are those of its cameras. -/
instance heapStateGpreS {G : Ghost.GSig.{max (u + 1) (v + 1)}} {N : Type v}
    [h : HeapLang.Examples.HeapStateGpreS_gen G] :
    HeapLang.Examples.HeapStateGpreS_gen (WorldSig.closedWith.{u, v} G N).G := h

end Lantana.WorldSig.closedWith

namespace Lantana.WorldSig.withLabels

/-- The cameras of HeapLang's ghost state at a world with labels are those of its cameras. -/
instance heapStateGpreS {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)}
    [h : HeapLang.Examples.HeapStateGpreS_gen G] :
    HeapLang.Examples.HeapStateGpreS_gen (WorldSig.withLabels G U).G := h

end Lantana.WorldSig.withLabels

namespace Lantana.HeapLang.Examples

/-- The cameras of HeapLang's ghost state, before allocation, at a world. -/
abbrev HeapStateGpreS (GF : WorldSig.{u}) := HeapStateGpreS_gen GF.G

open Iris Iris.BI Iris.Std NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang

/-- The world of the examples, with fairness assumptions indexed by `Idx`. -/
abbrev ExFairGF (Idx : Type) : WorldSig.{1} := WorldSig.closed (exG Idx)

/-- The world of the examples with no fairness assumption. -/
abbrev ExGF : WorldSig.{1} := ExFairGF Empty

variable {Idx : Type}

/-! ## The classes of the examples -/

/-- The cameras of the ticket lock (slots 51–55). -/
instance : TicketLock.TicketLockG (ExFairGF Idx) where
  ticketG := ⟨(ElemG.ofEqLift 51 rfl : ElemG (ExFairGF Idx)
    (HeapView Int (Agree (DiscreteO TicketLock.TicketInfo)) TicketLock.TMap))⟩
  oblG := ⟨(ElemG.ofEqLift 52 rfl : ElemG (ExFairGF Idx) (MapR Int (Option OblId) TicketLock.TMap))⟩
  tokenG := { elemG := ElemG.ofEqLift 53 rfl }
  configG := ElemG.ofEqLift 54 rfl
  aliveG := { elemG := ElemG.ofEqLift 55 rfl }

/-- The cameras of the ticket lock with a monotone `next`: those of the ticket lock and the
monotone naturals of slot 21. -/
instance : TicketLockMono.TicketLockMonoG (ExFairGF Idx) where
  toTicketLockG := inferInstance
  monoG := ⟨inferInstance⟩

/-- The cameras of the queue: its list of elements (slot 50) and its inbox (the ghost variable
of obligation ids of slot 20). -/
instance : Queue.QueueG (ExFairGF Idx) where
  queueG := { elemG := ElemG.ofEqLift 50 rfl }
  dataG := inferInstance

/-- The cameras of the starvation-free ticket lock: the lock level (slot 40) and the maps from
tickets to obligations (41) and to acknowledgements (42). -/
instance : TicketLock2.TicketLock2G (ExFairGF Idx) := {}

/-- The camera of the handoff: the ghost variable of obligation ids of slot 20. -/
instance : Handoff.HandoffG (ExFairGF Idx) := {}

end Lantana.HeapLang.Examples
