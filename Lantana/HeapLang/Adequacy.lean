/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Ranks
public import Lantana.BaseLogic.Ranks.ClosedWorld
public import Lantana.Trace.Adequacy.Temporal

/-! # HeapLang's ghost state for adequacy

The cameras of HeapLang's ghost state before allocation (`HeapStateGpreS_gen`; at a world
`HeapStateGpreS`, given at every world with native labels by those of its ghost signature), their
allocation for an initial state and pool (`heapState_init`), and the pieces of the initial threads
that the adequacy theorems hand (`init_threads`). A closed world gives the cameras: those of the
examples in `Lantana/HeapLang/Examples/Cameras.lean`. -/

@[expose] public noncomputable section

universe u

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Lantana Lantana.Model Lantana.Language

/-- The cameras of HeapLang's ghost state, before allocation: the heap (with its meta data)
and the thread-expression map. -/
class HeapStateGpreS_gen (G : GSig) where
  [genHeapPre : genHeapPreS_gen Loc (Option Val) G HeapF]
  [threadMapPre : GhostMapG_gen G ThreadId Exp ThreadMap]

attribute [reducible, instance] HeapStateGpreS_gen.genHeapPre HeapStateGpreS_gen.threadMapPre

/-- The cameras of HeapLang's ghost state, before allocation, at a world. -/
abbrev HeapStateGpreS (GF : WorldSig.{u}) := HeapStateGpreS_gen GF.G

/-! ## Allocating HeapLang's ghost state -/

section Alloc
variable {PROP : Type _} {G : GSig} [GhostG PROP G] [HeapStateGpreS_gen G]

/-- The ghost state of HeapLang from its names. -/
abbrev HeapStateGS_gen.ofNames (γh γm γt : GName) : HeapStateGS_gen G where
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
  iexists HeapStateGS_gen.ofNames γh γm γt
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

end Lantana.HeapLang

namespace Lantana.WorldSig.withLabels

/-- At every world `withLabels G U` with native labels, the cameras of HeapLang's ghost state,
before allocation, are those of `G`. -/
instance heapStateGpreS {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)}
    [NoStepIndex.NativeLabel U] [h : HeapLang.HeapStateGpreS_gen G] :
    HeapLang.HeapStateGpreS_gen (WorldSig.withLabels G U).G := h

end Lantana.WorldSig.withLabels
