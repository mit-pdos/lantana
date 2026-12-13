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
paradox; 40–42: ticket locks; 50–55: the queue and the ticket lock). Its instances, those of
`exG Idx` at the closed world, are `TemporalGpreS Idx Exp State Empty (ExFairGF Idx).I
(ExFairGF Idx).G`, `HeapStateGpreS (ExFairGF Idx).G` and the cameras of the examples. An example
adds a camera by a slot of `exG` and an instance in a section of its own at the end of the file.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples

open Iris Iris.BI Iris.Std NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang

/-- The world of the examples, with fairness assumptions indexed by `Idx`. -/
abbrev ExFairGF (Idx : Type) : WorldSig.{2} := WorldSig.closed (exG Idx)

/-- The world of the examples with no fairness assumption. -/
abbrev ExGF : WorldSig.{2} := ExFairGF Empty

variable {Idx : Type}

/-! ## The obligation model, the registry and the history -/

instance : GhostMapG (ExFairGF Idx).G OblId Bool OblMap :=
  inferInstanceAs (GhostMapG (exG Idx) OblId Bool OblMap)
instance : GhostMapG (ExFairGF Idx).G OblId OblNames OblMap :=
  inferInstanceAs (GhostMapG (exG Idx) OblId OblNames OblMap)
instance : ElemG (ExFairGF Idx) (Agree (DiscreteO Fuel)) :=
  inferInstanceAs (Ghost.ElemG (exG Idx) (Agree (DiscreteO Fuel)))
instance : ElemG (ExFairGF Idx) (Bank Fuel) := inferInstanceAs (Ghost.ElemG (exG Idx) (Bank Fuel))
instance : GhostMapG (ExFairGF Idx).G OblId GName OblMap :=
  inferInstanceAs (GhostMapG (exG Idx) OblId GName OblMap)
instance : ElemG (ExFairGF Idx) (BCred Fuel) := inferInstanceAs (Ghost.ElemG (exG Idx) (BCred Fuel))
instance : GhostMapG (ExFairGF Idx).G Parent OblIds ParentMap :=
  inferInstanceAs (GhostMapG (exG Idx) Parent OblIds ParentMap)
instance : GhostMapG (ExFairGF Idx).G ThreadId ThreadStatus ThreadMap :=
  inferInstanceAs (GhostMapG (exG Idx) ThreadId ThreadStatus ThreadMap)
instance : GhostMapG (ExFairGF Idx).G ThreadId OblIds ThreadMap :=
  inferInstanceAs (GhostMapG (exG Idx) ThreadId OblIds ThreadMap)
instance : MonoListPG (ExFairGF Idx).G MEvent := inferInstanceAs (MonoListPG (exG Idx) MEvent)
instance : GhostMapG (ExFairGF Idx).G FairWitId (Idx × Nat) FairWitMap :=
  inferInstanceAs (GhostMapG (exG Idx) FairWitId (Idx × Nat) FairWitMap)
instance : ElemG (ExFairGF Idx) (Idx → MonoNat) :=
  inferInstanceAs (Ghost.ElemG (exG Idx) (Idx → MonoNat))
instance :
    MonoListG (ExFairGF Idx).G (Nat × RegEntry (ExFairGF Idx).I (EventCfg Exp State Empty)) :=
  inferInstanceAs
    (MonoListG (exG Idx) (Nat × RegEntry Ordinals.Ordinal.{1} (EventCfg Exp State Empty)))
instance : MonoListG (ExFairGF Idx).G (HistEntry Exp State Empty) :=
  inferInstanceAs (MonoListG (exG Idx) (HistEntry Exp State Empty))

instance : OSatGpreS (ExFairGF Idx).G := inferInstanceAs (OSatGpreS (exG Idx))

instance : OWitGpreS (ExFairGF Idx).G := inferInstanceAs (OWitGpreS (exG Idx))

instance : OForestGpreS (ExFairGF Idx).G := inferInstanceAs (OForestGpreS (exG Idx))

instance : OFairGpreS Idx (ExFairGF Idx).G := inferInstanceAs (OFairGpreS Idx (exG Idx))

instance : ModelGpreS Idx (ExFairGF Idx).G := inferInstanceAs (ModelGpreS Idx (exG Idx))

instance : RegGpreS Exp State Empty (ExFairGF Idx).I (ExFairGF Idx).G := {}

instance : TemporalGpreS Idx Exp State Empty (ExFairGF Idx).I (ExFairGF Idx).G := {}

/-! ## HeapLang -/

instance : HeapStateGpreS (ExFairGF Idx).G := inferInstanceAs (HeapStateGpreS (exG Idx))

/-! ## The cameras of the examples -/

instance : GhostVarG (ExFairGF Idx).G OblId := inferInstanceAs (GhostVarG (exG Idx) OblId)

instance : MonoNatG (ExFairGF Idx).G := inferInstanceAs (MonoNatG (exG Idx))

instance : GhostMapG (ExFairGF Idx).G Nat OblId OblMap :=
  inferInstanceAs (GhostMapG (exG Idx) Nat OblId OblMap)

instance : LockLevelG (ExFairGF Idx).G := inferInstanceAs (LockLevelG (exG Idx))

instance : GhostMapG (ExFairGF Idx).G Int OblId IntMap :=
  inferInstanceAs (GhostMapG (exG Idx) Int OblId IntMap)

instance : GhostMapG (ExFairGF Idx).G Int Bool IntMap :=
  inferInstanceAs (GhostMapG (exG Idx) Int Bool IntMap)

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
