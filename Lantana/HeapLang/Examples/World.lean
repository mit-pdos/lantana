/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ghost.Lib.MonoNat
public import Lantana.HeapLang.Examples.Lib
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
`exG Idx`: those of the obligation model with fairness assumptions indexed by `Idx` (slots 0–11),
the registry and the history of HeapLang (12–13), HeapLang's heap and thread map (14–17), and
those of the examples (20–22: handoff and paradox; 40–42: ticket locks). Its instances are
`TemporalGpreS Idx Exp State Empty (ExFairGF Idx).I (ExFairGF Idx).G`,
`HeapStateGpreS (ExFairGF Idx)` and the cameras of the examples. An example adds a camera by a
slot of `exG` and an instance in a section of its own at the end of the file.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples

open Iris Iris.BI Iris.Std NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang

/-- The ghost map from `K` to `V` over the finite maps `H`, as a camera. -/
abbrev MapR (K V : Type) (H : Type → Type) [LawfulFiniteMap H K] :=
  HeapView K (Agree (DiscreteO V)) H

/-- The cameras of the examples, with fairness assumptions indexed by `Idx`. The cameras in
`Type` and `Type 1` are lifted to `Type 2`, the universe of fuel. -/
def exG (Idx : Type) : GSig.{2} := fun
  | 0 => ⟨ULift.{2} (MapR OblId Bool OblMap)⟩
  | 1 => ⟨ULift.{2} (MapR OblId OblNames OblMap)⟩
  | 2 => ⟨Agree (DiscreteO Fuel)⟩
  | 3 => ⟨Bank Fuel⟩
  | 4 => ⟨ULift.{2} (MapR OblId GName OblMap)⟩
  | 5 => ⟨BCred Fuel⟩
  | 6 => ⟨ULift.{2} (MapR Parent OblIds ParentMap)⟩
  | 7 => ⟨ULift.{2} (MapR ThreadId ThreadStatus ThreadMap)⟩
  | 8 => ⟨ULift.{2} (MapR ThreadId OblIds ThreadMap)⟩
  | 9 => ⟨MonoList (DiscreteO MEvent)⟩
  | 10 => ⟨ULift.{2} (MapR FairWitId (Idx × Nat) FairWitMap)⟩
  | 11 => ⟨ULift.{2} (Idx → MonoNat)⟩
  | 12 => ⟨MonoList (DiscreteO (Nat × RegEntry Ordinals.Ordinal.{1} (EventCfg Exp State Empty)))⟩
  | 13 => ⟨ULift.{2} (MonoList (DiscreteO (HistEntry Exp State Empty)))⟩
  | 14 => ⟨ULift.{2} (MapR Loc (Option Val) HeapF)⟩
  | 15 => ⟨ULift.{2} (MapR Loc GName HeapF)⟩
  | 16 => ⟨ULift.{2} MetaUR⟩
  | 17 => ⟨ULift.{2} (MapR ThreadId Exp ThreadMap)⟩
  | 20 => ⟨ULift.{2} (GhostVarR OblId)⟩
  | 21 => ⟨ULift.{2} MonoNat⟩
  | 22 => ⟨ULift.{2} (MapR Nat OblId OblMap)⟩
  | 40 => ⟨ULift.{2} LockLevelR⟩
  | 41 => ⟨ULift.{2} (MapR Int OblId IntMap)⟩
  | 42 => ⟨ULift.{2} (MapR Int Bool IntMap)⟩
  | 50 => ⟨ULift.{2} (GhostVarR (List (Val × OblIds)))⟩
  | 51 => ⟨ULift.{2} (HeapView Int (Agree (DiscreteO TicketLock.TicketInfo)) TicketLock.TMap)⟩
  | 52 => ⟨ULift.{2} (MapR Int (Option OblId) TicketLock.TMap)⟩
  | 53 => ⟨ULift.{2} (GhostVarR Int)⟩
  | 54 => ⟨ULift.{2} (AuthMra (α := Layer) (· ≤ ·))⟩
  | 55 => ⟨ULift.{2} (GhostVarR Unit)⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The world of the examples, with fairness assumptions indexed by `Idx`. -/
abbrev ExFairGF (Idx : Type) : WorldSig.{2} := WorldSig.closed (exG Idx)

/-- The world of the examples with no fairness assumption. -/
abbrev ExGF : WorldSig.{2} := ExFairGF Empty

variable {Idx : Type}

/-! ## The obligation model, the registry and the history -/

instance : GhostMapG (ExFairGF Idx).G OblId Bool OblMap := ⟨ElemG.ofEqLift 0 rfl⟩
instance : GhostMapG (ExFairGF Idx).G OblId OblNames OblMap := ⟨ElemG.ofEqLift 1 rfl⟩
instance : ElemG (ExFairGF Idx) (Agree (DiscreteO Fuel)) := ElemG.ofEq 2 rfl
instance : ElemG (ExFairGF Idx) (Bank Fuel) := ElemG.ofEq 3 rfl
instance : GhostMapG (ExFairGF Idx).G OblId GName OblMap := ⟨ElemG.ofEqLift 4 rfl⟩
instance : ElemG (ExFairGF Idx) (BCred Fuel) := ElemG.ofEq 5 rfl
instance : GhostMapG (ExFairGF Idx).G Parent OblIds ParentMap := ⟨ElemG.ofEqLift 6 rfl⟩
instance : GhostMapG (ExFairGF Idx).G ThreadId ThreadStatus ThreadMap := ⟨ElemG.ofEqLift 7 rfl⟩
instance : GhostMapG (ExFairGF Idx).G ThreadId OblIds ThreadMap := ⟨ElemG.ofEqLift 8 rfl⟩
instance : MonoListPG (ExFairGF Idx).G MEvent := ⟨ElemG.ofEq 9 rfl⟩
instance : GhostMapG (ExFairGF Idx).G FairWitId (Idx × Nat) FairWitMap := ⟨ElemG.ofEqLift 10 rfl⟩
instance : ElemG (ExFairGF Idx) (Idx → MonoNat) := ElemG.ofEqLift 11 rfl
instance :
    MonoListG (ExFairGF Idx).G (Nat × RegEntry (ExFairGF Idx).I (EventCfg Exp State Empty)) :=
  ⟨ElemG.ofEq 12 rfl⟩
instance : MonoListG (ExFairGF Idx).G (HistEntry Exp State Empty) := ⟨ElemG.ofEqLift 13 rfl⟩

instance : OSatGpreS (ExFairGF Idx).G where
  boundG := inferInstance
  bankG := inferInstance

instance : OWitGpreS (ExFairGF Idx).G where
  credG := inferInstance

instance : OForestGpreS (ExFairGF Idx).G := {}

instance : OFairGpreS Idx (ExFairGF Idx).G where
  witG := inferInstance
  recordG := inferInstance
  countsG := inferInstance

instance : ModelGpreS Idx (ExFairGF Idx).G := {}

instance : RegGpreS Exp State Empty (ExFairGF Idx).I (ExFairGF Idx).G := {}

instance : TemporalGpreS Idx Exp State Empty (ExFairGF Idx).I (ExFairGF Idx).G := {}

/-! ## HeapLang -/

instance : HeapStateGpreS (ExFairGF Idx) where
  genHeapPre :=
    { heap := ⟨ElemG.ofEqLift 14 rfl⟩
      metaInfo := ⟨ElemG.ofEqLift 15 rfl⟩
      metaData := ElemG.ofEqLift 16 rfl }
  threadMapPre := ⟨ElemG.ofEqLift 17 rfl⟩

/-! ## The cameras of the examples -/

instance : GhostVarG (ExFairGF Idx).G OblId where
  elemG := ElemG.ofEqLift 20 rfl

instance : MonoNatG (ExFairGF Idx).G where
  elem := ElemG.ofEqLift 21 rfl
  name := 0

instance : GhostMapG (ExFairGF Idx).G Nat OblId OblMap := ⟨ElemG.ofEqLift 22 rfl⟩

instance : LockLevelG (ExFairGF Idx).G := ⟨ElemG.ofEqLift 40 rfl⟩

instance : GhostMapG (ExFairGF Idx).G Int OblId IntMap := ⟨ElemG.ofEqLift 41 rfl⟩

instance : GhostMapG (ExFairGF Idx).G Int Bool IntMap := ⟨ElemG.ofEqLift 42 rfl⟩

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
