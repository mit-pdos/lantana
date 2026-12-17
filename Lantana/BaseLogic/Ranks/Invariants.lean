/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

The section on the invariant heap is adapted from Iris-Lean's `Iris.BI.Lib.InvHeap`, whose
header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Markus de Medeiros
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.BaseLogic.Invariants
public import Lantana.BaseLogic.CInvariants
public import Lantana.BaseLogic.InvHeap
public import Lantana.BaseLogic.Ranks.Ghost
public import NoStepIndex.Model.InvTower.Invariants

/-! # The ranks of invariants

A body `P` of rank `r` (`HasRank P r`) is stored under the native label of its own
representative (`Stored.native`), so `inv N P` needs no other premise. That handle is the
tower's `invP` at the local names of `↑N` (`inv_eq_invP`): it has rank `Rank.succ r`, its floor
at `r` is `False` (`floor_inv`) and it does not fit at `r` (`not_fits_inv`). Cancelable
invariants and the invariant heap take their ranks from it; their tokens and points-to
assertions have the least rank. The section on the invariant heap, adapted from Iris-Lean,
holds only the ranks of the assertions of `Lantana.BaseLogic.InvHeap`.
See `docs/program-logic.md`, §2.2. -/

@[expose] public noncomputable section

/-! ## Native storage of invariants in the tower

The handle of any label of rank `r` fits at `Rank.succ r` (`fits_invL`). -/

namespace Lantana
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex

universe u

variable {GF : WorldSig.{u}} [G : InvGS GF]

/-- Native storage: a body of rank `r` is stored under the native label of its representative at
`r`. -/
instance Stored.native {P : IProp GF} {r : GF.I} [HasRank P r] :
    Stored P (⟨r, NativeLabel.encode (repr r P)⟩ : GF.Labels) :=
  ⟨ReadsNative.read_repr (D := G.interp) HasRank.fits⟩

section

variable {N : Namespace} {P : IProp GF} {r : GF.I}

omit G in
/-- The handle of a label of rank `r` is the tower's handle in the namespace at rank `r`. -/
theorem invL_eq_nspace (N : Namespace) (c : GF.Labels) :
    invL (PROP := IProp GF) N c = NoStepIndex.inv (nspace c.1 (Mask.localNames ↑N)) c := by
  refine Pred.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · refine (?_ : invL (PROP := IProp GF) N c ⊢ _) x h
    unfold invL NoStepIndex.inv
    iintro ⟨%k, %hk, #Ht⟩
    ihave %ha := Registry.tag_admits $$ Ht
    iexists k
    isplitr
    · ipureintro; exact ⟨ha.symm, hk⟩
    · iexact Ht
  · refine (?_ : NoStepIndex.inv (nspace c.1 (Mask.localNames ↑N)) c ⊢
      invL (PROP := IProp GF) N c) x h
    unfold invL NoStepIndex.inv
    iintro ⟨%k, %hk, #Ht⟩
    iexists k
    isplitr
    · ipureintro; exact hk.2
    · iexact Ht

omit G in
/-- The handle of a label of rank `r` fits at `Rank.succ r`. -/
theorem fits_invL (N : Namespace) (c : GF.Labels) :
    Fits (Rank.succ c.1) (invL (PROP := IProp GF) N c) := by
  rw [invL_eq_nspace]
  exact fits_inv (nspace_subset_below (Rank.lt_succ _))

/-- The handle of a body stored natively is the tower's `invP` at the local names of `↑N`. -/
theorem inv_eq_invP [HasRank P r] : inv N P = invP (Mask.localNames ↑N) P :=
  invL_eq_nspace N _

/-- The floor at `r` of the handle of an invariant of rank `r` is `False` (`floor_invAt`). -/
theorem floor_inv [HasRank P r] : floor r (inv N P) ⊢ iprop(False) := by
  rw [inv_eq_invP]; exact floor_invAt

/-- The handle of an invariant of rank `r` does not fit at `r` (`not_fits_invAt`). -/
theorem not_fits_inv [HasRank P r] : ¬Fits r (inv N P) := by
  rw [inv_eq_invP]; exact not_fits_invAt ((Mask.localNames_fresh N []).imp fun _ h => h.2)

end

/-- The handle of a body of rank `r` has rank `Rank.succ r`. -/
instance HasRank.inv {N : Namespace} {P : IProp GF} {r t : GF.I} [HasRank P r]
    [RankEq (Rank.succ r) t] : HasRank (inv N P) t := by
  rw [inv_eq_invP]; infer_instance

omit G in
/-- The handle of a label of rank `r` has rank `Rank.succ r`. -/
instance HasRank.invL {N : Namespace} {c : GF.Labels} {t : GF.I}
    [h : RankEq (Rank.succ c.1) t] : HasRank (invL (PROP := IProp GF) N c) t :=
  ⟨h.eq ▸ fits_invL N c⟩

end Lantana

/-! ## Cancelable invariants -/

namespace Lantana

open Iris Iris.BI NoStepIndex

universe u

namespace CancelableInvariant

variable {GF : WorldSig.{u}} [W : CInvG_gen GF.G]

instance instHasRankOwn (γ : GName) (p : Qp) :
    HasRank (own (PROP := IProp GF) γ p) Rank.zero := by
  unfold own; infer_instance

instance instHasRankCinv [InvGS GF] (N : Namespace) (γ : GName) (P : IProp GF) {r t : GF.I}
    [HasRank P r] [RankEq (Rank.succ r) t] : HasRank (cinv N γ P) t := by
  unfold cinv; infer_instance

end CancelableInvariant

end Lantana

/-! ## The invariant heap -/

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
