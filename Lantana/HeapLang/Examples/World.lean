/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Instances.Lib.GhostVar
public import Iris.BI.Lib.MonoNat
public import Lantana.HeapLang.Examples.Lib
public import Lantana.BaseLogic.LockLevel
public import Lantana.HeapLang.Examples.Queue

/-! # A closed world for the examples

The world `ExFairGF Idx` in which the adequacy corollaries of the examples are stated, at the
index type `Idx` of the declared fairness assumptions (`ExGF` at `Empty`): the ghost state of the
temporal layer before allocation (slots 0–15, as in the test world of
`LantanaTest.TrSpecModel`: world satisfaction and credits, obligations, witnesses, the forest,
the model history, the registry and the history; the bill map of the forest is in slot 23, the
records of the fairness witnesses and the counts of their assumptions, indexed by `Idx`, in
slots 24–25), the heap with its meta data (16–18) and the thread-expression map (19) of HeapLang,
a ghost variable of obligation ids for the handoff (20), and the counters (mono-nat, 21) and the
ghost map from indices to obligations (22) of the paradox, the lock level (40) and the ghost maps
from tickets to obligations (41) and to acknowledgements (42) of the starvation-free ticket lock.
Slots 50–55 hold the cameras of the queue of `Lantana.HeapLang.Examples.Queue` (its list of
elements, 50; its inbox is the ghost variable of slot 20) and of the ticket lock of
`Lantana.HeapLang.Examples.TicketLock` (51–55), for the task-queue clients. Its instances are
`TemporalGpreS Idx Exp State Empty (ExFairGF Idx)`, the premise of the adequacy theorems,
`HeapStateGpreS (ExFairGF Idx)`, from which `heapState_init` allocates HeapLang's ghost state,
and the cameras of the examples (`TicketLockG`, `QueueG`, …).

Universes: as in `LantanaTest.TrSpecModel`, the slots holding ordinals are `ULiftOF.{4}` of
`constOFP` of the camera, the others `ULiftOF` of `constOF`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples

open Iris Iris.BI Iris.Std
open Ordinals Ordinal Lantana Lantana.Model Lantana.HeapLang

/-- The functor of saved trace predicates of HeapLang. -/
abbrev TrPredF : COFE.OFunctorPre :=
  DiscreteFunOF fun _ : Trace (EventCfg Exp State Empty) => LaterOF IdOF

/-- The contractivity of the ghost variable's functor, as `GhostVarG` expects it (here, instance
search would find Lantana's `constOFP_rFunctorContractive` instead). -/
abbrev ghostVarFContractive : RFunctorContractive (GhostVarF OblId) :=
  @instRFunctorContractiveProdOF _ _ OFunctor.constOF_RFunctorContractive
    instRFunctorContractiveAgreeRFOfOFunctorContractive

/-- The contractivity of a ghost variable's functor, as `GhostVarG` expects it. -/
abbrev ghostVarOfFContractive (A : Type) : RFunctorContractive (GhostVarF A) :=
  @instRFunctorContractiveProdOF _ _ OFunctor.constOF_RFunctorContractive
    instRFunctorContractiveAgreeRFOfOFunctorContractive

/-- The world of the examples, with fairness assumptions indexed by `Idx`. -/
def ExFairGF (Idx : Type) : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨ULiftOF (constOF CoPsetDisjL)⟩
  | 2 => ⟨ULiftOF (constOF (DisjointLeibnizSet PosSet))⟩
  | 3 => ⟨ULiftOF.{4} (CreditF Ordinal.{1})⟩
  | 4 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO Bool)) OblMap))⟩
  | 5 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO OblNames)) OblMap))⟩
  | 6 => ⟨ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel)))⟩
  | 7 => ⟨ULiftOF.{4} (constOFP (Bank Fuel))⟩
  | 8 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO GName)) OblMap))⟩
  | 9 => ⟨ULiftOF.{4} (constOFP (BCred Fuel))⟩
  | 10 => ⟨ULiftOF (constOF (HeapView Parent (Agree (DiscreteO OblIds)) ParentMap))⟩
  | 11 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO ThreadStatus)) ThreadMap))⟩
  | 12 => ⟨ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent)))⟩
  | 13 => ⟨ULiftOF (constOF (MonoList (DiscreteO (Nat × RegEntry))))⟩
  | 14 => ⟨DFracAgree.DFracAgreeRF TrPredF⟩
  | 15 => ⟨ULiftOF (constOF (MonoList (DiscreteO (HistEntry Exp State Empty))))⟩
  | 16 => ⟨ULiftOF (constOF (HeapView Loc (Agree (DiscreteO (Option Val))) HeapF))⟩
  | 17 => ⟨ULiftOF (constOF (HeapView Loc (Agree (DiscreteO GName)) HeapF))⟩
  | 18 => ⟨ULiftOF (constOF MetaUR)⟩
  | 19 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO Exp)) ThreadMap))⟩
  | 20 => { F := ULiftOF (GhostVarF OblId)
            contractive := @ULiftOF.instRFunctorContractive _ ghostVarFContractive }
  | 21 => ⟨ULiftOF MonoNatRF⟩
  | 22 => ⟨ULiftOF (constOF (HeapView Nat (Agree (DiscreteO OblId)) OblMap))⟩
  | 23 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO OblIds)) ThreadMap))⟩
  | 24 => ⟨ULiftOF (constOF (HeapView FairWitId (Agree (DiscreteO (Idx × Nat)))
      FairWitMap))⟩
  | 25 => ⟨ULiftOF (constOF (Idx → MonoNat))⟩
  | 40 => ⟨ULiftOF.{4} LockLevelF⟩
  | 41 => ⟨ULiftOF (constOF (HeapView Int (Agree (DiscreteO OblId)) IntMap))⟩
  | 42 => ⟨ULiftOF (constOF (HeapView Int (Agree (DiscreteO Bool)) IntMap))⟩
  | 50 => { F := ULiftOF (GhostVarF (List (Val × OblIds)))
            contractive :=
              @ULiftOF.instRFunctorContractive _ (ghostVarOfFContractive (List (Val × OblIds))) }
  | 51 => ⟨ULiftOF.{4} (constOFP (HeapView Int (Agree (DiscreteO TicketLock.TicketInfo))
      TicketLock.TMap))⟩
  | 52 => { F := ULiftOF (constOF (HeapView Int (Agree (DiscreteO (Option OblId))) TicketLock.TMap))
            contractive := @ULiftOF.instRFunctorContractive _ OFunctor.constOF_RFunctorContractive }
  | 53 => { F := ULiftOF (GhostVarF Int)
            contractive := @ULiftOF.instRFunctorContractive _ (ghostVarOfFContractive Int) }
  | 54 => ⟨ULiftOF.{4} (constOFP (AuthMra (α := Layer) (· ≤ ·)))⟩
  | 55 => { F := ULiftOF (GhostVarF Unit)
            contractive := @ULiftOF.instRFunctorContractive _ (ghostVarOfFContractive Unit) }
  | _ => ⟨constOFU Unit⟩

/-- The world of the examples with no fairness assumption. -/
abbrev ExGF : BundledGFunctors.{0} := ExFairGF Empty

variable {Idx : Type}

instance : WsatGpreS (ExFairGF Idx) where
  inv := ElemG.ofEq 0 (by unfold ExFairGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold ExFairGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold ExFairGF; rfl)

instance : TlcGpreS (ExFairGF Idx) where
  elem := (ElemG.ofEq 3 (by unfold ExFairGF; rfl)).ofLift

instance : InvGpreS (ExFairGF Idx) where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

instance : OSatGpreS (ExFairGF Idx) where
  stateG := ⟨ElemG.ofEqLift 4 (by unfold ExFairGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 5 (by unfold ExFairGF; rfl)⟩
  boundG := (ElemG.ofEq 6 (by unfold ExFairGF; rfl) :
    ElemG (ExFairGF Idx) (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 7 (by unfold ExFairGF; rfl) :
    ElemG (ExFairGF Idx) (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

instance : OWitGpreS (ExFairGF Idx) where
  namesG := ⟨ElemG.ofEqLift 8 (by unfold ExFairGF; rfl)⟩
  credG := (ElemG.ofEq 9 (by unfold ExFairGF; rfl) :
    ElemG (ExFairGF Idx) (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

instance : OForestGpreS (ExFairGF Idx) where
  kidsG := ⟨ElemG.ofEqLift 10 (by unfold ExFairGF; rfl)⟩
  statusG := ⟨ElemG.ofEqLift 11 (by unfold ExFairGF; rfl)⟩
  billG := ⟨ElemG.ofEqLift 23 (by unfold ExFairGF; rfl)⟩

instance : MHistGpreS (ExFairGF Idx) where
  elem := (ElemG.ofEq 12 (by unfold ExFairGF; rfl) :
    ElemG (ExFairGF Idx) (ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent))))).ofLift

instance : OFairGpreS Idx (ExFairGF Idx) where
  witG := inferInstance
  recordG := ⟨ElemG.ofEqLift 24 (by unfold ExFairGF; rfl)⟩
  countsG := ElemG.ofEqLift 25 (by unfold ExFairGF; rfl)

instance : ModelGpreS Idx (ExFairGF Idx) where

instance : RegGpreS Exp State Empty (ExFairGF Idx) where
  listG := ⟨ElemG.ofEqLift 13 (by unfold ExFairGF; rfl)⟩
  predG := { elemG := ElemG.ofEq 14 (by unfold ExFairGF; rfl) }

instance : MonoListG (ExFairGF Idx) (HistEntry Exp State Empty) :=
  ⟨ElemG.ofEqLift 15 (by unfold ExFairGF; rfl)⟩

instance : TemporalGpreS Idx Exp State Empty (ExFairGF Idx) where

instance : HeapStateGpreS (ExFairGF Idx) where
  genHeapPre :=
    { heap := ⟨ElemG.ofEqLift 16 (by unfold ExFairGF; rfl)⟩
      metaInfo := ⟨ElemG.ofEqLift 17 (by unfold ExFairGF; rfl)⟩
      metaData := ElemG.ofEqLift 18 (by unfold ExFairGF; rfl) }
  threadMapPre := ⟨ElemG.ofEqLift 19 (by unfold ExFairGF; rfl)⟩

instance : GhostVarG (ExFairGF Idx) OblId where
  elemG := @ElemG.ofEqLift _ (GhostVarF OblId) ghostVarFContractive _ 20
    (by unfold ExFairGF; rfl)

instance : MonoNatG (ExFairGF Idx) where
  elem := ElemG.ofEqLift 21 (by unfold ExFairGF; rfl)
  name := 0

instance : GhostMapG (ExFairGF Idx) Nat OblId OblMap :=
  ⟨ElemG.ofEqLift 22 (by unfold ExFairGF; rfl)⟩

instance : LockLevelG (ExFairGF Idx) where
  elem := (ElemG.ofEq 40 (by unfold ExFairGF; rfl) :
    ElemG (ExFairGF Idx) (ULiftOF.{4} LockLevelF)).ofLift

instance : GhostMapG (ExFairGF Idx) Int OblId IntMap :=
  ⟨ElemG.ofEqLift 41 (by unfold ExFairGF; rfl)⟩

instance : GhostMapG (ExFairGF Idx) Int Bool IntMap := ⟨ElemG.ofEqLift 42 (by unfold ExFairGF; rfl)⟩

/-- The cameras of the ticket lock (slots 51–55). -/
instance : TicketLock.TicketLockG (ExFairGF Idx) where
  ticketG := ⟨(ElemG.ofEq 51 (by unfold ExFairGF; rfl) : ElemG (ExFairGF Idx) (ULiftOF.{4}
    (constOFP (HeapView Int (Agree (DiscreteO TicketLock.TicketInfo)) TicketLock.TMap)))).ofLift⟩
  oblG := ⟨@ElemG.ofEqLift (ExFairGF Idx) (constOF (HeapView Int (Agree (DiscreteO (Option OblId)))
    TicketLock.TMap)) OFunctor.constOF_RFunctorContractive _ 52 (by unfold ExFairGF; rfl)⟩
  tokenG := { elemG :=
    @ElemG.ofEqLift _ (GhostVarF Int) (ghostVarOfFContractive Int) _ 53 (by unfold ExFairGF; rfl) }
  configG := (ElemG.ofEq 54 (by unfold ExFairGF; rfl) : ElemG (ExFairGF Idx) (ULiftOF.{4}
    (constOFP (AuthMra (α := Layer) (· ≤ ·))))).ofLift
  aliveG := { elemG :=
    (@ElemG.ofEqLift _ (GhostVarF Unit) (ghostVarOfFContractive Unit) _ 55
      (by unfold ExFairGF; rfl)) }

/-- The cameras of the queue: its list of elements (slot 50) and its inbox (the ghost variable
of obligation ids of slot 20). -/
instance : Queue.QueueG (ExFairGF Idx) where
  queueG := { elemG :=
    (@ElemG.ofEqLift _ (GhostVarF (List (Val × OblIds))) (ghostVarOfFContractive _) _ 50
      (by unfold ExFairGF; rfl)) }
  dataG := inferInstance

end Lantana.HeapLang.Examples
