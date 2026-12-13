/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GhostMap
public import Lantana.BaseLogic.Ranks.Ghost.Own

/-! # The ranks of ghost maps

In the tower, `ghost_map_auth` and `ghost_map_elem` own ghost state in the base: they have the least
rank. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.Std HeapView PartialMap Iris.Algebra ORA BI ProofMode NoStepIndex Ghost

universe u

section lemmas

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}

variable {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K] [GhostMapG_gen G K V H]
open LawfulPartialMap

/-- A ghost map has the least rank. -/
instance HasRank.ghost_map_auth (γ : GName) (dq : DFrac) (m : H V) :
    HasRank (Lantana.ghost_map_auth γ dq m : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_map_auth; infer_instance

/-- An element of a ghost map has the least rank. -/
instance HasRank.ghost_map_elem (γ : GName) (dq : DFrac) (k : K) (v : V) :
    HasRank (Lantana.ghost_map_elem γ dq k v : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_map_elem; infer_instance

end lemmas

end Lantana
end
