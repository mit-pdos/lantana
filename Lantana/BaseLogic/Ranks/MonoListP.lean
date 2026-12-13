/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Iris-Lean's `Iris.BI.Lib.MonoList`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Markus de Medeiros
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.BaseLogic.MonoListP
public import Lantana.BaseLogic.Ranks.IProp

/-! # The ranks of append-only lists of any universe

In the tower, `MonoListP.authOwn`, `MonoListP.lbOwn` and `MonoListP.idxOwn` own ghost state in the
base: they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.MonoList NoStepIndex

universe v

namespace MonoListP

variable {GF : WorldSig} {α : Type v} [MonoListPG_gen GF.G α]

/-- The authority has the least rank. -/
instance authOwn_hasRank (γ : GName) (dq : DFrac) (l : List α) :
    HasRank (MonoListP.authOwn γ dq l : IProp GF) Rank.zero := by
  unfold MonoListP.authOwn; infer_instance

/-- A prefix has the least rank. -/
instance lbOwn_hasRank (γ : GName) (l : List α) :
    HasRank (MonoListP.lbOwn γ l : IProp GF) Rank.zero := by
  unfold MonoListP.lbOwn; infer_instance

/-- An entry has the least rank. -/
instance idxOwn_hasRank (γ : GName) (i : Nat) (a : α) :
    HasRank (MonoListP.idxOwn γ i a : IProp GF) Rank.zero := by
  unfold MonoListP.idxOwn; infer_instance

end MonoListP

end Lantana
