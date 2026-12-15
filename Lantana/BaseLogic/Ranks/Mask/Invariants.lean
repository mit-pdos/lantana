/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Mask.FUpd
public import Lantana.BaseLogic.Mask.Invariants
public import NoStepIndex.Model.InvTower.Invariants

/-! # Native storage of invariants in the tower

A body `P` of rank `r` (`HasRank P r`) is stored under the label of its own representative
(`Stored.native`, by `dec_native`), so `inv N P` needs no other premise. That handle is the
tower's `invP` at the local names of `↑N` (`inv_eq_invP`): it has rank `Rank.succ r`
(`HasRank.inv`), its floor at `r` is `False` (`floor_inv`) and it does not fit at `r`
(`not_fits_inv`).  The handle of any label of rank `r` fits at `Rank.succ r` (`fits_invL`), and
has that rank by instance (`HasRank.invL`). -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex

universe u

variable {GF : WorldSig.{u}} [G : InvGS GF]

/-- Native storage: a body of rank `r` is stored under the label of its representative at `r`. -/
instance Stored.native {P : IProp GF} {r : GF.I} [HasRank P r] :
    Stored P (⟨r, .inl (repr r P)⟩ : Label GF.I (GRes GF.G) GF.F GF.U) :=
  ⟨dec_native HasRank.fits⟩

namespace Mask

variable {N : Namespace} {P : IProp GF} {r : GF.I}

omit G in
/-- The handle of a label of rank `r` is the tower's handle in the namespace at rank `r`. -/
theorem invL_eq_nspace (N : Namespace) (c : Label GF.I (GRes GF.G) GF.F GF.U) :
    invL (PROP := IProp GF) N c = NoStepIndex.inv (nspace c.1 (localNames ↑N)) c := by
  refine Pred.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · refine (?_ : invL (PROP := IProp GF) N c ⊢ _) x h
    unfold invL NoStepIndex.inv
    iintro ⟨%k, %hk, #Ht⟩
    ihave %ha := Registry.tag_admits $$ Ht
    iexists k
    isplitr
    · ipureintro; exact ⟨ha.symm, hk⟩
    · iexact Ht
  · refine (?_ : NoStepIndex.inv (nspace c.1 (localNames ↑N)) c ⊢ invL (PROP := IProp GF) N c)
      x h
    unfold invL NoStepIndex.inv
    iintro ⟨%k, %hk, #Ht⟩
    iexists k
    isplitr
    · ipureintro; exact hk.2
    · iexact Ht

omit G in
/-- The handle of a label of rank `r` fits at `Rank.succ r`. -/
theorem fits_invL (N : Namespace) (c : Label GF.I (GRes GF.G) GF.F GF.U) :
    Fits (Rank.succ c.1) (invL (PROP := IProp GF) N c) := by
  rw [invL_eq_nspace]
  exact fits_inv (nspace_subset_below (Rank.lt_succ _))

/-- The handle of a body stored natively is the tower's `invP` at the local names of `↑N`. -/
theorem inv_eq_invP [HasRank P r] : inv N P = invP (localNames ↑N) P :=
  invL_eq_nspace N _

/-- The floor at `r` of the handle of an invariant of rank `r` is `False` (`floor_invAt`). -/
theorem floor_inv [HasRank P r] : floor r (inv N P) ⊢ iprop(False) := by
  rw [inv_eq_invP]; exact floor_invAt

/-- The handle of an invariant of rank `r` does not fit at `r` (`not_fits_invAt`). -/
theorem not_fits_inv [HasRank P r] : ¬Fits r (inv N P) := by
  rw [inv_eq_invP]; exact not_fits_invAt ((localNames_fresh N []).imp fun _ h => h.2)

end Mask

/-- The handle of a body of rank `r` has rank `Rank.succ r`. -/
instance HasRank.inv {N : Namespace} {P : IProp GF} {r t : GF.I} [HasRank P r]
    [RankEq (Rank.succ r) t] : HasRank (Mask.inv N P) t := by
  rw [Mask.inv_eq_invP]; infer_instance

omit G in
/-- The handle of a label of rank `r` has rank `Rank.succ r`. -/
instance HasRank.invL {N : Namespace} {c : Label GF.I (GRes GF.G) GF.F GF.U} {t : GF.I}
    [h : RankEq (Rank.succ c.1) t] : HasRank (Mask.invL (PROP := IProp GF) N c) t :=
  ⟨h.eq ▸ Mask.fits_invL N c⟩

export Mask (floor_inv not_fits_inv fits_invL)

end Lantana

end
