/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Iris-Lean's `Iris.BI.Lib.InvHeap`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Markus de Medeiros
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.BaseLogic.InvHeap
public import Lantana.BaseLogic.Ranks.Ghost.Lib.GenHeap
public import Lantana.BaseLogic.Ranks.Mask.Invariants
public import Lantana.BaseLogic.Ranks.Mask.FUpd

/-! # The ranks of the invariant heap

In the tower, the body `invHeapInvP` and the assertions `l ↦_I v` and `l ↦_I □` have the least rank,
and the invariant `invHeapInv` the next one. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.Std Std.PartialMap Std.LawfulPartialMap Iris.Algebra ORA Iris.BI Iris.ProofMode

open Agree Auth BigSepM Excl Heap NoStepIndex

universe u

open InvHeapGS_gen

section definitions

variable {GF : WorldSig.{u}} {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]

variable [InvGS GF] [genHeapGS_gen L V GF.G H] [InvHeapGS_gen L V GF.G H]

omit [InvGS GF] in
instance instHasRankInvHeapInvP :
    HasRank (invHeapInvP (PROP := IProp GF) (L := L) (V := V)) Rank.zero := by
  unfold invHeapInvP; infer_instance

end definitions

section lemmas

variable {GF : WorldSig.{u}} {L V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H L]

variable [InvGS GF] [InvHeapGS_gen L V GF.G H]

instance instHasRankInvPointsTo (l : L) (I : V → Prop) : HasRank (l ↦_I □ :
    IProp GF) Rank.zero := by
  unfold invPointsTo
  infer_instance

instance instHasRankInvPointsToOwn (l : L) (I : V → Prop) v : HasRank (l ↦_I v :
    IProp GF) Rank.zero := by
  unfold invPointsToOwn
  infer_instance

instance instHasRankInvHeapInv [genHeapGS_gen L V GF.G H] :
    HasRank (invHeapInv (PROP := IProp GF) (L := L) (V := V)) (Rank.succ Rank.zero) := by
  unfold invHeapInv
  infer_instance

variable [genHeapGS_gen L V GF.G H]

variable [DecidableEq L]

end lemmas

end Lantana
