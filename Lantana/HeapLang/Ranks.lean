/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.ProgramLogic.Ranks

/-! # HeapLang in the tower

HeapLang's ghost state at a world, `HeapStateGS GF` (the heap and the thread map) and
`HeapGS GF` (with the temporal layer at the levels of the world), the forms at a world of
`HeapStateGS_gen` and `HeapGS_gen`; and the ranks of HeapLang's assertions: the token
`threadExpr i C e` and the state interpretation own ghost state in the base, so they have the
least rank. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris NoStepIndex

universe u

/-- HeapLang's heap and thread map, at a world. -/
abbrev HeapStateGS (GF : WorldSig.{u}) := HeapStateGS_gen GF.G

/-- HeapLang's ghost state, at a world. -/
abbrev HeapGS (GF : WorldSig.{u}) := HeapGS_gen GF.I GF.G

variable {GF : WorldSig} [HeapStateGS_gen GF.G]

instance threadExpr_hasRank (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    HasRank (threadExpr (PROP := IProp GF) i C e) Rank.zero := by
  unfold threadExpr; infer_instance

instance stateInterp_hasRank (σ : State) (tp : ThreadPool Exp) :
    HasRank (stateInterp (PROP := IProp GF) σ tp) Rank.zero := by
  unfold stateInterp; infer_instance

end Lantana.HeapLang
