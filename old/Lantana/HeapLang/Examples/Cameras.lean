/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Adequacy
public import Lantana.Trace.Cameras
public import Lantana.BaseLogic.Ghost.GhostVar
public import Lantana.BaseLogic.Ghost.MonoNat
public import Lantana.BaseLogic.LockLevel
public import Lantana.Algebra.AuthMra
public import Lantana.Prelude.OrdinalLevel

/-! # The cameras of the examples

`exG Idx`, the cameras of the examples with fairness assumptions indexed by `Idx`: those of the
temporal layer of HeapLang, HeapLang's heap and thread map, and those of the examples. Its
instances need no model of the logic. The allocation of HeapLang's ghost state and the pieces of
the initial threads are in `Lantana/HeapLang/Adequacy.lean`. The tower world of the examples is
built from `exG` in `Lantana/HeapLang/Examples/World.lean`. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang Lantana.Language

/-- The ghost map from `K` to `V` over the finite maps `H`, as a camera. -/
abbrev MapR (K V : Type) (H : Type → Type) [LawfulFiniteMap H K] :=
  HeapView K (Agree (DiscreteO V)) H

/-- Finite maps from integers (the tickets of the ticket locks). -/
abbrev IntMap (V : Type _) := Std.ExtTreeMap Int V compare

/-- The cameras of HeapLang's ghost state (slots 14–17) and of the examples (20–22, 40–42,
50–55). The cameras in `Type` and `Type 1` are lifted to `Type 2`, the universe of fuel. -/
def exX : GSig.{2} := fun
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
  | 51 => ⟨ULift.{2} (HeapView Int (Agree (DiscreteO (Option (OblId × Layer × Measure)))) IntMap)⟩
  | 52 => ⟨ULift.{2} (MapR Int (Option OblId) IntMap)⟩
  | 53 => ⟨ULift.{2} (GhostVarR Int)⟩
  | 54 => ⟨ULift.{2} (AuthMra (α := Layer) (· ≤ ·))⟩
  | 55 => ⟨ULift.{2} (GhostVarR Unit)⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The cameras of the examples, with fairness assumptions indexed by `Idx`: those of the
temporal layer of HeapLang (slots 0–13, `temporalG`), then `exX`. -/
abbrev exG (Idx : Type) : GSig.{2} := temporalG Idx Exp State Empty exX

variable {Idx : Type}

/-! ## HeapLang -/

instance : HeapStateGpreS_gen (exG Idx) where
  genHeapPre :=
    { heap := ⟨Ghost.ElemG.ofEqLift 14 rfl⟩
      metaInfo := ⟨Ghost.ElemG.ofEqLift 15 rfl⟩
      metaData := Ghost.ElemG.ofEqLift 16 rfl }
  threadMapPre := ⟨Ghost.ElemG.ofEqLift 17 rfl⟩

/-! ## The cameras of the examples -/

instance : GhostVarG_gen (exG Idx) OblId where
  elemG := Ghost.ElemG.ofEqLift 20 rfl

instance : MonoNatG_gen (exG Idx) where
  elem := Ghost.ElemG.ofEqLift 21 rfl
  name := 0

instance : GhostMapG_gen (exG Idx) Nat OblId OblMap := ⟨Ghost.ElemG.ofEqLift 22 rfl⟩

instance : LockLevelG_gen (exG Idx) := ⟨Ghost.ElemG.ofEqLift 40 rfl⟩

instance : GhostMapG_gen (exG Idx) Int OblId IntMap := ⟨Ghost.ElemG.ofEqLift 41 rfl⟩

instance : GhostMapG_gen (exG Idx) Int Bool IntMap := ⟨Ghost.ElemG.ofEqLift 42 rfl⟩

end Lantana.HeapLang.Examples
