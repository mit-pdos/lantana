/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Iris-Lean's `Iris.Instances.Lib.GhostMap`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Сухарик (@suhr)
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.BaseLogic.GhostMapP
public import Lantana.BaseLogic.Ranks.IProp

/-! # The ranks of ghost maps of any universe

In the tower, `ghostMapPAuth` and `ghostMapPElem` own ghost state in the base: they have the least
rank. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.Std HeapView PartialMap Iris.Algebra ORA BI Iris.ProofMode NoStepIndex

section lemmas

variable {GF : WorldSig} {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K]

variable [GhostMapPG_gen GF.G K V H]

open LawfulPartialMap

/-- A ghost map has the least rank. -/
instance HasRank.ghostMapPAuth (γ : GName) (dq : DFrac) (m : H V) :
    HasRank (Lantana.ghostMapPAuth γ dq m : IProp GF) Rank.zero := by
  unfold Lantana.ghostMapPAuth; infer_instance

/-- An element of a ghost map has the least rank. -/
instance HasRank.ghostMapPElem (γ : GName) (dq : DFrac) (k : K) (v : V) :
    HasRank (Lantana.ghostMapPElem γ dq k v : IProp GF) Rank.zero := by
  unfold Lantana.ghostMapPElem; infer_instance

end lemmas

end Lantana
