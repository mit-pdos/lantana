/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.Trace.Cameras
public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ghost.Lib.MonoNat
public import Lantana.BaseLogic.LockLevel
public import Lantana.Algebra.AuthMra
public import Lantana.Prelude.OrdinalLevel

/-! # The cameras of the examples

`exG Idx`, the cameras of the examples with fairness assumptions indexed by `Idx`: those of the
temporal layer of HeapLang (slots 0–13, `temporalG` of `Lantana/Trace/Cameras.lean`), HeapLang's
heap and thread map (14–17), and those of the examples (20–22, 40–42, 50–55). Its instances need
no model of the logic: `TemporalGpreS Idx Exp State Empty Ordinals.Ordinal.{1} (exG Idx)`,
`HeapStateGpreS` and the cameras of the examples. `heapState_init` allocates HeapLang's ghost
state for an initial state, and `init_threads` hands the initial threads their pieces, over any
model of the logic.
The tower world of the examples is built from `exG` in `Lantana/HeapLang/Examples/World.lean`. -/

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

/-- The cameras of HeapLang's ghost state, before allocation: the heap (with its meta data)
and the thread-expression map. -/
class HeapStateGpreS_gen (G : GSig) where
  [genHeapPre : genHeapPreS_gen Loc (Option Val) G HeapF]
  [threadMapPre : GhostMapG_gen G ThreadId Exp ThreadMap]

attribute [reducible, instance] HeapStateGpreS_gen.genHeapPre HeapStateGpreS_gen.threadMapPre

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

/-! ## Allocating HeapLang's ghost state -/

section Alloc
variable {PROP : Type _} {G : GSig} [GhostG PROP G] [HeapStateGpreS_gen G]

/-- The ghost state of HeapLang from its names. -/
abbrev _root_.Lantana.HeapLang.HeapStateGS_gen.ofNames (γh γm γt : GName) : HeapStateGS_gen G where
  genHeap := ⟨γh, γm⟩
  threadMap := inferInstance
  threadMapName := γt

/-- Allocation of HeapLang's ghost state for the state `σ` and the pool `tp`: the state
interpretation, a points-to and a meta token for each location of `σ`, and a token for each
thread of `tp`. -/
theorem heapState_init (σ : State) (tp : ThreadPool Exp) :
    ⊢@{PROP} |==> ∃ _ : HeapStateGS_gen G, HeapLang.stateInterp σ tp ∗
      bigSepM (M := HeapF) (fun l v => l ↦ v) σ.heap ∗
      bigSepM (M := HeapF) (fun l _ => metaToken l ⊤) σ.heap ∗
      ([∗list] j ↦ e ∈ tp, threadExpr j [] e) := by
  imod genHeap_init_names (L := Loc) (V := Option Val) (G := G) (H := HeapF) σ.heap with
    ⟨%γh, %γm, Hh, Hpts, Hmeta⟩
  imod ghost_map_alloc (G := G) (K := ThreadId) (V := Exp) (H := ThreadMap)
    (ThreadPool.toMap tp) with ⟨%γt, Ha, Hfr⟩
  imodintro
  iexists Lantana.HeapLang.HeapStateGS_gen.ofNames γh γm γt
  isplitl [Hh Ha]
  · unfold HeapLang.stateInterp
    iframe
  iframe Hpts Hmeta
  unfold ThreadPool.toMap
  ihave Hfr := (BigSepM.bigSepM_map_seq (PROP := PROP) (M' := ThreadMap) (start := 0)
    (l := tp)).mp $$ Hfr
  unfold threadExpr
  simp only [Nat.zero_add, ProgramLogic.EctxItemLanguage.fill_nil]
  iexact Hfr

end Alloc

/-- The pieces of the initial threads that the adequacy theorems hand, for HeapLang: no thread
is crashed (`init_threads_of_not_crashed`), so every thread gets its running handle, its empty
children and its empty bill. -/
theorem init_threads {PROP : Type _} {G : GSig} {Nm K : Type _} [LogicG PROP G Nm K]
    {Idx : Type} [ModelGS_gen Idx G] (σ : State) (tp : ThreadPool Exp) :
    ([∗list] j ∈ List.range tp.length,
        (⌜¬Cfg.Crashed (tp, σ) j⌝ -∗ thActive j ∗ thKids j ∅) ∗ thCarriers j ∅) ⊢@{PROP}
      [∗list] j ∈ List.range tp.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅ :=
  init_threads_of_not_crashed fun _ ⟨e, _, hc⟩ => not_crashed e σ hc

end Lantana.HeapLang.Examples
