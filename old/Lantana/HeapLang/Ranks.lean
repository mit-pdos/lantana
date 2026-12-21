/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.HeapLang.Adequacy
public import Lantana.ProgramLogic.Ranks
public import Lantana.BaseLogic.Ranks.ClosedWorld

/-! # HeapLang in the tower

HeapLang's ghost state at a world, `HeapStateGS GF` (the heap and the thread map) and
`HeapGS GF` (with the temporal layer at the levels of the world), the forms at a world of
`HeapStateGS_gen` and `HeapGS_gen`; its cameras before allocation at a world, `HeapStateGpreS GF`,
given at every world with native labels by those of its ghost signature; and the ranks of
HeapLang's assertions: the token `threadExpr i C e` and the state interpretation own ghost state
in the base, so they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris NoStepIndex

universe u

/-- HeapLang's heap and thread map, at a world. -/
abbrev HeapStateGS (GF : WorldSig.{u}) := HeapStateGS_gen GF.G

/-- HeapLang's ghost state, at a world. -/
abbrev HeapGS (GF : WorldSig.{u}) := HeapGS_gen GF.I GF.G

/-- The cameras of HeapLang's ghost state, before allocation, at a world. -/
abbrev HeapStateGpreS (GF : WorldSig.{u}) := HeapStateGpreS_gen GF.G

variable {GF : WorldSig} [HeapStateGS_gen GF.G]

instance threadExpr_hasRank (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    HasRank (threadExpr (PROP := IProp GF) i C e) Rank.zero := by
  unfold threadExpr; infer_instance

instance stateInterp_hasRank (σ : State) (tp : ThreadPool Exp) :
    HasRank (stateInterp (PROP := IProp GF) σ tp) Rank.zero := by
  unfold stateInterp; infer_instance

end Lantana.HeapLang

namespace Lantana.WorldSig.withLabels

universe u

/-- At every world `withLabels G U` with native labels, the cameras of HeapLang's ghost state,
before allocation, are those of `G`. -/
instance heapStateGpreS {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)}
    [NoStepIndex.NativeLabel U] [h : HeapLang.HeapStateGpreS_gen G] :
    HeapLang.HeapStateGpreS_gen (WorldSig.withLabels G U).G := h

end Lantana.WorldSig.withLabels
