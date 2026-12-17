/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.Temporal
public import Lantana.Prelude.OrdinalLevel

/-! # The cameras of the temporal layer

`temporalG Idx Expr State Event X` lists the cameras of the obligation model with fairness
assumptions indexed by `Idx` (slots 0–11), the registry of the language `Expr State Event`, whose
entries are indexed by the levels `Ordinals.Ordinal.{1}` (12), and its history (13); every other
slot `n` is the slot `n` of the cameras `X` of a development. Its instances, stated once for every
`X`, give `TemporalGpreS_gen`; a closed world over it (`WorldSig.closed`) has the classes of the
temporal layer before allocation. The examples of HeapLang build their cameras from it
(`Lantana/HeapLang/Examples/Cameras.lean`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.Std Lantana.Model

/-- The cameras of the temporal layer, then those of `X` from slot 14 on. The cameras in `Type`
and `Type 1` are lifted to `Type 2`, the universe of fuel. -/
def temporalG (Idx Expr State Event : Type) (X : GSig.{2}) : GSig.{2} := fun
  | 0 => ⟨ULift.{2} (HeapView OblId (Agree (DiscreteO Bool)) OblMap)⟩
  | 1 => ⟨ULift.{2} (HeapView OblId (Agree (DiscreteO OblNames)) OblMap)⟩
  | 2 => ⟨Agree (DiscreteO Fuel)⟩
  | 3 => ⟨Bank Fuel⟩
  | 4 => ⟨ULift.{2} (HeapView OblId (Agree (DiscreteO GName)) OblMap)⟩
  | 5 => ⟨BCred Fuel⟩
  | 6 => ⟨ULift.{2} (HeapView Parent (Agree (DiscreteO OblIds)) ParentMap)⟩
  | 7 => ⟨ULift.{2} (HeapView ThreadId (Agree (DiscreteO ThreadStatus)) ThreadMap)⟩
  | 8 => ⟨ULift.{2} (HeapView ThreadId (Agree (DiscreteO OblIds)) ThreadMap)⟩
  | 9 => ⟨MonoList (DiscreteO MEvent)⟩
  | 10 => ⟨ULift.{2} (HeapView FairWitId (Agree (DiscreteO (Idx × Nat))) FairWitMap)⟩
  | 11 => ⟨ULift.{2} (Idx → MonoNat)⟩
  | 12 => ⟨MonoList (DiscreteO (Nat × RegEntry Ordinals.Ordinal.{1} (EventCfg Expr State Event)))⟩
  | 13 => ⟨ULift.{2} (MonoList (DiscreteO (HistEntry Expr State Event)))⟩
  | n => X n

variable {Idx Expr State Event : Type} {X : GSig.{2}}

/-- The cameras, abbreviated in the instances. -/
local notation "T" => temporalG Idx Expr State Event X

instance : GhostMapG_gen T OblId Bool OblMap := ⟨Ghost.ElemG.ofEqLift 0 rfl⟩
instance : GhostMapG_gen T OblId OblNames OblMap := ⟨Ghost.ElemG.ofEqLift 1 rfl⟩
instance : Ghost.ElemG T (Agree (DiscreteO Fuel)) := Ghost.ElemG.ofEq 2 rfl
instance : Ghost.ElemG T (Bank Fuel) := Ghost.ElemG.ofEq 3 rfl
instance : GhostMapG_gen T OblId GName OblMap := ⟨Ghost.ElemG.ofEqLift 4 rfl⟩
instance : Ghost.ElemG T (BCred Fuel) := Ghost.ElemG.ofEq 5 rfl
instance : GhostMapG_gen T Parent OblIds ParentMap := ⟨Ghost.ElemG.ofEqLift 6 rfl⟩
instance : GhostMapG_gen T ThreadId ThreadStatus ThreadMap := ⟨Ghost.ElemG.ofEqLift 7 rfl⟩
instance : GhostMapG_gen T ThreadId OblIds ThreadMap := ⟨Ghost.ElemG.ofEqLift 8 rfl⟩
instance : MonoListG_gen T MEvent := ⟨Ghost.ElemG.ofEq 9 rfl⟩
instance : GhostMapG_gen T FairWitId (Idx × Nat) FairWitMap := ⟨Ghost.ElemG.ofEqLift 10 rfl⟩
instance : Ghost.ElemG T (Idx → MonoNat) := Ghost.ElemG.ofEqLift 11 rfl
instance : MonoListG_gen T (Nat × RegEntry Ordinals.Ordinal.{1} (EventCfg Expr State Event)) :=
  ⟨Ghost.ElemG.ofEq 12 rfl⟩
instance : MonoListG_gen T (HistEntry Expr State Event) := ⟨Ghost.ElemG.ofEqLift 13 rfl⟩

instance : OSatGpreS_gen T where
  boundG := inferInstance
  bankG := inferInstance

instance : OWitGpreS_gen T where
  credG := inferInstance

instance : OForestGpreS_gen T := {}

instance : OFairGpreS_gen Idx T where
  witG := inferInstance
  recordG := inferInstance
  countsG := inferInstance

instance : ModelGpreS_gen Idx T := {}

instance : RegGpreS_gen Expr State Event Ordinals.Ordinal.{1} T := {}

instance : TemporalGpreS_gen Idx Expr State Event Ordinals.Ordinal.{1} T := {}

end Lantana
