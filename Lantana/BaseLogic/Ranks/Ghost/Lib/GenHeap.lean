/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GenHeap
public import Lantana.BaseLogic.Ranks.Ghost.Lib.GhostMap

/-! # The ranks of the generic heap

In the tower, `pointsTo`, `genHeapInterp`, `metaToken` and `metaInfo` own ghost state in the base:
they have the least rank. -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.Std Iris.Algebra ORA BI ProofMode NoStepIndex Ghost

universe u

section lemmas

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}

variable {L V : Type _} {H : outParam <| Type _ → Type _} [Std.LawfulFiniteMap H L]
variable [genHeapGS_gen L V G H]

open genHeapGS_gen Std.PartialMap Std.FiniteMap

variable {l : L} {dq dq₁ dq₂ : DFrac} {v v₁ v₂ : V} {q : Qp} {ioΦ ioq : InOut}

/-- A points-to has the least rank. -/
instance HasRank.genHeap_pointsTo (l : L) (dq : DFrac) (v : V) :
    HasRank (Lantana.pointsTo l dq v : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.pointsTo; infer_instance

/-- The state interpretation has the least rank. -/
instance HasRank.genHeapInterp (σ : H V) :
    HasRank (Lantana.genHeapInterp σ : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.genHeapInterp; infer_instance

/-- A meta token has the least rank. -/
instance HasRank.metaToken (l : L) (E : CoPset) :
    HasRank (Lantana.metaToken l E : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.metaToken; infer_instance

/-- Meta data has the least rank. -/
instance HasRank.metaInfo {A : Type _} [Pos.Countable A] (l : L) (N : Namespace) (x : A) :
    HasRank (Lantana.metaInfo l N x : IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.metaInfo; infer_instance

end lemmas

end Lantana
end
