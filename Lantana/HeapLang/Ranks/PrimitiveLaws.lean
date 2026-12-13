/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.ProgramLogic.Ranks

/-! # The ranks of HeapLang's assertions

In the tower, the token `threadExpr i C e` of a thread's expression and the state interpretation
`stateInterp σ tp` own ghost state in the base: they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris NoStepIndex

variable {GF : WorldSig} [HeapStateGS_gen GF.G]

instance threadExpr_hasRank (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    HasRank (threadExpr (PROP := IProp GF) i C e) Rank.zero := by
  unfold threadExpr; infer_instance

instance stateInterp_hasRank (σ : State) (tp : ThreadPool Exp) :
    HasRank (stateInterp (PROP := IProp GF) σ tp) Rank.zero := by
  unfold stateInterp; infer_instance

end Lantana.HeapLang
