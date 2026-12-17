/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Own
public import Lantana.BaseLogic.Ghost.Lib.GhostMap
public import Lantana.BaseLogic.Ghost.Lib.GenHeap
public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ghost.Lib.MonoList
public import Lantana.BaseLogic.Ghost.Lib.MonoNat
public import Lantana.BaseLogic.Ghost.Lib.MonoZ
public import Lantana.BaseLogic.LockLevel
public import Lantana.BaseLogic.Ranks.Logic

/-! # The ranks of ghost ownership

In the tower, `iOwn γ a` is ownership of the base, so it fits at every rank (`fits_iOwn`) and has
the least rank (`iOwn_hasRank`). Every assertion of the ghost libraries owns ghost state only,
so it has the least rank too: ghost maps, the generic heap, ghost variables, append-only lists,
monotone naturals and integers, and lock levels. See `docs/program-logic.md`, §2.2. -/

@[expose] public noncomputable section

/-! ## Ghost ownership -/

namespace Lantana.Ghost
open Iris NoStepIndex

universe u v

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)]
  {G : GSig.{u}} {A : Type v} [ORA A] [E : ElemG G A]

theorem fits_iOwn (r : I) (γ : GName) (a : A) :
    Fits r (iOwn γ a : NoStepIndex.IProp I (GRes G) F) := by
  unfold iOwn; exact fits_ownM (livesBelow_base r _)

/-- Ownership of ghost state has the least rank. -/
instance iOwn_hasRank (γ : GName) (a : A) :
    HasRank (iOwn γ a : NoStepIndex.IProp I (GRes G) F) Rank.zero :=
  ⟨fits_iOwn _ γ a⟩

end Lantana.Ghost

/-! ## Ghost maps -/

namespace Lantana
open Iris Iris.Std HeapView PartialMap Iris.Algebra ORA BI ProofMode NoStepIndex Ghost

universe u

section lemmas

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}

variable {K V : Type _} {H : Type _ → Type _} [LawfulFiniteMap H K] [GhostMapG_gen G K V H]
open LawfulPartialMap

/-- A ghost map has the least rank. -/
instance HasRank.ghost_map_auth (γ : GName) (dq : DFrac) (m : H V) :
    HasRank (Lantana.ghost_map_auth γ dq m : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_map_auth; infer_instance

/-- An element of a ghost map has the least rank. -/
instance HasRank.ghost_map_elem (γ : GName) (dq : DFrac) (k : K) (v : V) :
    HasRank (Lantana.ghost_map_elem γ dq k v : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_map_elem; infer_instance

end lemmas

end Lantana

/-! ## The generic heap -/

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
    HasRank (Lantana.pointsTo l dq v : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.pointsTo; infer_instance

/-- The state interpretation has the least rank. -/
instance HasRank.genHeapInterp (σ : H V) :
    HasRank (Lantana.genHeapInterp σ : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.genHeapInterp; infer_instance

/-- A meta token has the least rank. -/
instance HasRank.metaToken (l : L) (E : CoPset) :
    HasRank (Lantana.metaToken l E : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.metaToken; infer_instance

/-- Meta data has the least rank. -/
instance HasRank.metaInfo {A : Type _} [Pos.Countable A] (l : L) (N : Namespace) (x : A) :
    HasRank (Lantana.metaInfo l N x : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.metaInfo; infer_instance

end lemmas

end Lantana

/-! ## Ghost variables -/

namespace Lantana
open Iris Iris.BI Iris.Std DFrac DFracAgree ProofMode NoStepIndex Ghost

universe u w
variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}} {A : Type w}
  [GhostVarG_gen G A]

/-- A ghost variable has the least rank. -/
instance HasRank.ghost_var (γ : GName) (dq : DFrac) (a : A) :
    HasRank (Lantana.ghost_var γ dq a : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold Lantana.ghost_var; infer_instance

end Lantana

/-! ## Append-only lists -/

namespace Lantana
open Iris BI MonoList NoStepIndex Ghost

universe u
namespace MonoList

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}} {α : Type _}
  [MonoListG_gen G α]

/-- The authority has the least rank. -/
instance auth_own_hasRank (γ : GName) (dq : DFrac) (l : List α) :
    HasRank (MonoList.auth_own γ dq l : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.auth_own; infer_instance

/-- A prefix has the least rank. -/
instance lb_own_hasRank (γ : GName) (l : List α) :
    HasRank (MonoList.lb_own γ l : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.lb_own; infer_instance

/-- An entry has the least rank. -/
instance idx_own_hasRank (γ : GName) (i : Nat) (a : α) :
    HasRank (MonoList.idx_own γ i a : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.idx_own; infer_instance

end MonoList

end Lantana

/-! ## Monotone naturals -/

namespace Lantana
open Iris Auth BI MonoNat NoStepIndex Ghost

universe u
namespace MonoNat

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
  [MonoNatG_gen G]

open MonoNatG_gen

variable {γ : GName}

/-- The authority has the least rank. -/
instance auth_own_hasRank (γ : GName) (dq : DFrac) (n : MaxNat) :
    HasRank (MonoNat.auth_own γ dq n : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold MonoNat.auth_own; infer_instance

/-- A lower bound has the least rank. -/
instance lb_own_hasRank (γ : GName) (n : MaxNat) :
    HasRank (MonoNat.lb_own γ n : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold MonoNat.lb_own; infer_instance

end MonoNat

end Lantana

/-! ## Monotone integers -/

namespace Lantana
open Iris BI NoStepIndex Ghost

universe u
namespace MonoZ

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}}
  [MonoZG_gen G]

variable {γ : GName}
/-- The authority has the least rank. -/
instance auth_own_hasRank (γ : GName) (dq : DFrac) (n : Int) :
    HasRank (MonoZ.auth_own γ dq n : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold MonoZ.auth_own; infer_instance

/-- A lower bound has the least rank. -/
instance lb_own_hasRank (γ : GName) (n : Int) :
    HasRank (MonoZ.lb_own γ n : NoStepIndex.IProp I (GRes G) F) Rank.zero := by
  unfold MonoZ.lb_own; infer_instance

end MonoZ

end Lantana

/-! ## Lock levels -/

namespace Lantana

open Iris Iris.BI Iris.ProofMode Lantana.AuthMra NoStepIndex

section LockLevel

variable {GF : WorldSig} [LockLevelG_gen GF.G]

/-- The authority has the least rank. -/
instance HasRank.lockLevel (γ : GName) (dq : DFrac) (ℓ : Layer) :
    HasRank (Lantana.lockLevel (PROP := IProp GF) γ dq ℓ) Rank.zero := by
  unfold Lantana.lockLevel; infer_instance

/-- A lower bound has the least rank. -/
instance HasRank.lockLevelLb (γ : GName) (ℓ : Layer) :
    HasRank (Lantana.lockLevelLb (PROP := IProp GF) γ ℓ) Rank.zero := by
  unfold Lantana.lockLevelLb; infer_instance

end LockLevel

end Lantana
