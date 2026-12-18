module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Combined.KnownFits
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.Examples.Model.Ghost.OneShot

/-! # A stored update, at the rank it speaks of

The two foundations combined in the model, with no program (`docs/consistent-knowledge.md`
§2.1). A masked update over the names below `b = Rank.succ r`, which may open every invariant of
rank `r`, is what is known for its validity (`valid r`, `update r`). It is stored in a cell of
rank `r` next to a one-shot token:

    cell c  ↦  (ownBase pending ∨ ownBase shot) ∗ □ G c

The validity is neither monotone nor antitone (`Examples/Model/Limits/WorldUpdate.lean`); no
variance of it is used. The update can be stored (`fits_update`, by `fits_known`); whoever takes
it out runs it (`cell_run`); its own proof may move a stored claim but not run it
(`finish_update`, `copy_update`), because the knowledge at which every claim is `True` is
generated (`update_valid_true`). The closed instance allocates the cell from its own handle and
runs it (`finish_run`); the last section runs it at a cut (`cell_runAt`). An update whose proof
runs a stored update of its own rank needs a measure or a step of a program.

Main statements: `fits_update`, `cell_run`, `finish_update`, `finish_adequate`, `cell_runAt`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Foundations.StoredUpdate
open Iris Iris.BI Iris.ProofMode ORA
open Ghost (OneShot)
open Ghost.OneShot (tokState tokState_shot)

universe u

/-! ## The setting -/

/-- The claims: what a stored update does. -/
inductive Claim where
  /-- The update that shoots the token of the cell that stores it. -/
  | finish
  /-- The update that copies the claim `c` of a cell into a fresh cell in the namespace `N`. -/
  | copy (N : Name → Prop) (c : Claim)

/-- The labels: the labels of every rank are the cells, whatever the carrier, and there is no
native label. A cell holds the token and a claim. -/
inductive CellU (_ : Type u) : Type u where
  /-- The cell of the claim `c`. -/
  | cell (c : Claim)

/-- The propositions of the example: the tower at the rank type `I`, over the one-shot cell, with
the ghost state of invariants whose labels are the cells. -/
abbrev WProp (I : Type u) [Rank I] : Type u := IProp I OneShot (Over CellU RegF)

variable {I : Type u} [Rank I]

/-- The handle of a cell of the claim `c`: the invariant of the label `cell c` at the rank `r`, in
the namespace `N`. -/
abbrev cellInv (N : Name → Prop) (r : I) (c : Claim) : WProp I := invAt N r (CellU.cell c)

/-- The postcondition of a claim of rank `r`: the shot token, or the handle of the fresh cell. -/
def post (r : I) : Claim → WProp I
  | .finish => ownBase .shot
  | .copy N c => cellInv N r c

open Classical in
/-- The interpretation of the cells at the knowledge `G`: a cell of rank `r` holds the token and
its claim read by `G`; a cell of another rank holds `True`. -/
def cellInterp (r : I) (G : Claim → WProp I) :
    (s : I) → LabelAt OneShot (Over CellU RegF) CellU s → WProp I
  | s, .cell c => if s = r then iprop(tokState ∗ □ G c) else iprop(True)

/-- The validity: a claim is valid at `G` when its update holds, a masked update over the names
below `Rank.succ r`, at the decoder of `G`, with all those names as both its masks. -/
def valid (r : I) (G : Claim → WProp I) (c : Claim) : WProp I :=
  fupd (below (Rank.succ r)) (dec (cellInterp r G)) (below (Rank.succ r)) (below (Rank.succ r))
    (post r c)

/-- The stored updates of rank `r`: what is known for the validity. -/
def update (r : I) : Claim → WProp I := Lattice.known (valid r)

variable {r : I} {G : Claim → WProp I} {c : Claim} {N N' : Name → Prop}

open Classical in
theorem cellInterp_cell (s : I) :
    cellInterp r G s (.cell c) = if s = r then iprop(tokState ∗ □ G c) else iprop(True) := rfl

theorem cellInterp_self : cellInterp r G r (.cell c) = iprop(tokState ∗ □ G c) := by
  simp [cellInterp_cell]

/-! ## 1. It can be stored -/

theorem fits_tokState (b : I) : Fits b (tokState : WProp I) :=
  (fits_ownBase b _).or (fits_ownBase b _)

theorem fits_post (r : I) (c : Claim) : Fits (Rank.succ r) (post r c : WProp I) := by
  cases c with
  | finish => exact fits_ownBase _ _
  | copy N c => exact fits_inv (nspace_subset_below (Rank.lt_succ r))

theorem cellInterp_stratified (hG : FitsAll (Rank.succ r) G) : Stratified (cellInterp r G) where
  fits s x := by
    cases x with
    | cell c =>
      rw [cellInterp_cell]
      split
      · next h => subst h; exact (fits_tokState _).sep (hG c).intuitionistically
      · exact fits_true _

theorem fits_valid (hG : FitsAll (Rank.succ r) G) : FitsAll (Rank.succ r) (valid r G) := by
  intro c
  haveI := cellInterp_stratified hG
  exact fits_fupd (NSet.Subset.refl _) (NSet.Subset.refl _) (fits_post r c)

/-- What is known fits at `Rank.succ r` (`fits_known`): a stored update of rank `r` is a
proposition of the rank of the invariants that it opens. -/
theorem fits_update : FitsAll (Rank.succ r) (update r : Claim → WProp I) :=
  fits_known fun _ hG => fits_valid hG

/-- The interpretation at the stored updates is stratified. -/
instance cellInterp_update_stratified : Stratified (cellInterp r (update r : Claim → WProp I)) :=
  cellInterp_stratified fits_update

/-! ## Cells -/

theorem cellInv_acc {E : NSet (IName I)} (hE : NSet.Subset (nspace r N) E) :
    cellInv N r c ⊢ fupd (below (Rank.succ r)) (dec (cellInterp r G)) E (NSet.diff E (nspace r N))
      iprop((tokState ∗ □ G c) ∗ ((tokState ∗ □ G c) -∗
        fupd (below (Rank.succ r)) (dec (cellInterp r G)) (NSet.diff E (nspace r N)) E emp)) :=
  cellInterp_self (G := G) ▸ invAt_acc _ (nspace_subset_below (Rank.lt_succ r)) hE

theorem cellInv_alloc {E : NSet (IName I)} (hN : PredInfinite N) :
    iprop(tokState ∗ □ G c) ⊢
      fupd (below (Rank.succ r)) (dec (cellInterp r G)) E E (cellInv N r c) :=
  cellInterp_self (G := G) ▸ invAt_alloc _ hN (nspace_subset_below (Rank.lt_succ r))

/-- Allocation of a cell of rank `r` from a body that may use the handle of the cell itself
(`invAt_alloc_self`). -/
theorem cellInv_alloc_self {E : NSet (IName I)} (hN : PredInfinite N) :
    (cellInv N r c -∗ iprop(tokState ∗ □ G c)) ⊢
      fupd (below (Rank.succ r)) (dec (cellInterp r G)) E E (cellInv N r c) :=
  cellInterp_self (G := G) ▸ invAt_alloc_self _ hN (nspace_subset_below (Rank.lt_succ r))

/-! ## 2. Whoever takes it out can run it -/

theorem cell_run_of (hG : ∀ c, G c ⊢ valid r G c) : cellInv N r c ⊢ valid r G c := by
  iintro #Hinv
  have hrun := hG c
  unfold valid at hrun ⊢
  imod cellInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r)) $$ Hinv
    with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod Hclose $$ [Htok]
  · isplitl [Htok]
    · iexact Htok
    · iexact HG
  iapply hrun
  iexact HG

/-- Whoever takes a stored update out runs it: at the decoder of the stored updates of rank `r`,
the handle of a cell of `c` gives the update of `c` (`Lattice.known_consistent`), with no
condition on the client. -/
theorem cell_run :
    cellInv N r c ⊢ fupd (below (Rank.succ r)) (dec (cellInterp r (update r)))
      (below (Rank.succ r)) (below (Rank.succ r)) (post r c) :=
  cell_run_of (Lattice.known_consistent (V := valid r))

/-! ## 3. The condition is on the proof that puts it in -/

theorem finish_valid : cellInv N r .finish ⊢ valid r G .finish := by
  unfold valid post
  iintro #Hinv
  imod cellInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r)) $$ Hinv
    with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ []
  · isplitl []
    · iright; iexact Hs
    · iexact HG
  imodintro
  iexact Hs

/-- `finish` is a stored update, from the handle of a cell of `finish`: its update shoots the
token of that cell and puts back the claim `G finish` that it finds there, which it cannot
unfold. -/
theorem finish_update : cellInv N r .finish ⊢ update r .finish :=
  Lattice.known_intro fun _ _ => finish_valid

theorem copy_valid (hN : PredInfinite N) : cellInv N' r c ⊢ valid r G (.copy N c) := by
  unfold valid post
  iintro #Hinv
  imod cellInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r)) $$ Hinv
    with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ []
  · isplitl []
    · iright; iexact Hs
    · iexact HG
  iapply cellInv_alloc hN
  isplitl []
  · iright; iexact Hs
  · iexact HG

/-- `copy N c` is a stored update: it moves the claim `G c` into a fresh cell without running
it. -/
theorem copy_update (hN : PredInfinite N) : cellInv N' r c ⊢ update r (.copy N c) :=
  Lattice.known_intro fun _ _ => copy_valid hN

/-! ## The closed instance -/

/-- The stored update, run: from the pending token, allocate the cell of `finish` at rank `r`
from a body proved from its own handle (`finish_update`, a handle of rank `Rank.succ r`), then
take the update out and run it (`cell_run`). -/
theorem finish_run (r : I) :
    (ownBase .pending : WProp I) ⊢ fupd (below (Rank.succ r)) (dec (cellInterp r (update r)))
      (below (Rank.succ r)) (below (Rank.succ r)) (ownBase .shot) := by
  change _ ⊢ fupd _ _ _ _ (post r .finish)
  iintro Hp
  imod cellInv_alloc_self (G := update r) (N := fun _ => True) (r := r) (c := .finish)
    PredInfinite.true $$ [Hp] with #Hinv
  · iintro #Hinv
    isplitl [Hp]
    · ileft; iexact Hp
    · imodintro
      iapply finish_update
      iexact Hinv
  iapply cell_run
  iexact Hinv

/-- Adequacy of the closed instance: a pure consequence of the shot token is true
(`fupd_soundness`). -/
theorem finish_adequate {φ : Prop} (h : (ownBase .shot : WProp I) ⊢ ⌜φ⌝) : φ :=
  fupd_soundness (b := OneShot.pending) trivial ((finish_run Rank.zero).trans (fupd_mono h))

/-! ## What cannot be had -/

/-- A stored claim gives the proof of a claim nothing to run: what is known is valid at the
knowledge where every claim is `True` (`Lattice.known_elim_true`), where a cell holds its token and
nothing else. -/
theorem update_valid_true : update r c ⊢ valid r (fun _ => iprop(True)) c :=
  Lattice.known_elim_true c

/-! ## At a cut -/

theorem fits_updateAt {u : Claim → WProp I} (hu : FitsAll (Rank.succ r) u) :
    FitsAll (Rank.succ r) (Lattice.knownAt u (valid r)) :=
  fits_knownAt hu fun _ hG => fits_valid hG

/-- Whoever takes it out runs it, at a cut (`Lattice.knownAt_consistent`). -/
theorem cell_runAt {u : Claim → WProp I} :
    cellInv N r c ⊢ fupd (below (Rank.succ r)) (dec (cellInterp r (Lattice.knownAt u (valid r))))
      (below (Rank.succ r)) (below (Rank.succ r)) (post r c) :=
  cell_run_of (Lattice.knownAt_consistent (V := valid r))

end Foundations.StoredUpdate
end NoStepIndex

end
