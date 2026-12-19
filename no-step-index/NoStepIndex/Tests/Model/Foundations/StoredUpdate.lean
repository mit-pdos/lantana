module

public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Soundness
public import NoStepIndex.Model.Combined.KnownFits
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.Tests.Model.Ghost.OneShot

/-! # A stored update, at the rank it speaks of

A masked update that opens the invariants of rank `r`, stored in a cell of rank `r` as what is
known for its validity (`docs/consistent-knowledge.md` §2.1): it fits (`fits_update`), whoever
takes it out runs it (`cell_run`), and its own proof may move a stored claim but not run it. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Foundations.StoredUpdate
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Ghost (OneShot)
open Ghost.OneShot (tokState tokState_shot)

universe u

/-! ## The setting -/

/-- The claims: what a stored update does. -/
inductive Claim where
  /-- The update that shoots the token of the cell that stores it. -/
  | finish
  /-- The update that copies the claim `c` of a cell into a fresh cell in the namespace `N`. -/
  | copy (N : NSet Name) (c : Claim)

/-- The labels: at every rank the cells, and no native label. -/
inductive CellU (_ : Type u) : Type u where
  /-- The cell of the claim `c`. -/
  | cell (c : Claim)

/-- The propositions: the tower over the one-shot cell, with invariants at the labels `CellU`. -/
abbrev WProp (I : Type u) [Rank I] : Type u := IProp I OneShot (Over CellU RegF)

variable {I : Type u} [Rank I]

/-- The handle of a cell of the claim `c`: the invariant of the label `cell c` at the rank `r`. -/
abbrev cellInv (N : NSet Name) (r : I) (c : Claim) : WProp I := invAt N r (CellU.cell c)

/-- The postcondition of a claim of rank `r`: the shot token, or the handle of the fresh cell. -/
def post (r : I) : Claim → WProp I
  | .finish => ownBase .shot
  | .copy N c => cellInv N r c

open Classical in
/-- The interpretation of the cells at the knowledge `G`: a cell of rank `r` holds the token and
its claim read by `G`. -/
def cellInterp (r : I) (G : Claim → WProp I) :
    (s : I) → LabelAt OneShot (Over CellU RegF) CellU s → WProp I
  | s, .cell c => if s = r then iprop(tokState ∗ □ G c) else iprop(True)

/-- The validity: the update of the claim, at the decoder of `G`, from the full mask. -/
def valid (r : I) (G : Claim → WProp I) (c : Claim) : WProp I :=
  fupd (.rank (Rank.succ r)) (dec (cellInterp r G)) ⊤ ⊤ (post r c)

/-- The stored updates of rank `r`: what is known for the validity. -/
def update (r : I) : Claim → WProp I := Lattice.known (valid r)

variable {r : I} {G : Claim → WProp I} {c : Claim} {N N' : NSet Name}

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
  | copy N c => exact fits_invAt (Rank.lt_succ r)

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
  exact fits_fupd (Std.lt_of_le_of_lt (Rank.zero_le r) (Rank.lt_succ r)) (fits_post r c)

theorem fits_update : FitsAll (Rank.succ r) (update r : Claim → WProp I) :=
  fits_known fun _ hG => fits_valid hG

instance cellInterp_update_stratified : Stratified (cellInterp r (update r : Claim → WProp I)) :=
  cellInterp_stratified fits_update

/-! ## Cells -/

theorem cellInv_acc {E : NSet Name} (hNE : N ⊆ E) :
    cellInv N r c ⊢ fupd (.rank (Rank.succ r)) (dec (cellInterp r G)) E (E \ N)
      iprop((tokState ∗ □ G c) ∗ ((tokState ∗ □ G c) -∗
        fupd (.rank (Rank.succ r)) (dec (cellInterp r G)) (E \ N) E emp)) :=
  cellInterp_self (G := G) ▸ invAt_acc _ hNE

theorem cellInv_alloc {E : NSet Name} (N : NSet Name) [InfiniteNames N] :
    iprop(tokState ∗ □ G c) ⊢
      fupd (.rank (Rank.succ r)) (dec (cellInterp r G)) E E (cellInv N r c) :=
  cellInterp_self (G := G) ▸ invAt_alloc _ N

theorem cellInv_alloc_self {E : NSet Name} (N : NSet Name) [InfiniteNames N] :
    (cellInv N r c -∗ iprop(tokState ∗ □ G c)) ⊢
      fupd (.rank (Rank.succ r)) (dec (cellInterp r G)) E E (cellInv N r c) :=
  cellInterp_self (G := G) ▸ invAt_alloc_self _ N

/-! ## 2. Whoever takes it out can run it -/

theorem cell_run_of (hG : ∀ c, G c ⊢ valid r G c) : cellInv N r c ⊢ valid r G c := by
  iintro #Hinv
  have hrun := hG c
  unfold valid at hrun ⊢
  imod cellInv_acc (NSet.subset_univ N) $$ Hinv with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod Hclose $$ [$Htok $HG]
  iapply hrun $$ HG

/-- Whoever takes a stored update out runs it, with no condition on the client. -/
theorem cell_run :
    cellInv N r c ⊢ fupd (.rank (Rank.succ r)) (dec (cellInterp r (update r)))
      ⊤ ⊤ (post r c) :=
  cell_run_of (Lattice.known_consistent (V := valid r))

/-! ## 3. The condition is on the proof that puts it in -/

theorem finish_valid : cellInv N r .finish ⊢ valid r G .finish := by
  unfold valid post
  iintro #Hinv
  imod cellInv_acc (NSet.subset_univ N) $$ Hinv with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ [$HG]
  · iright; iexact Hs
  imodintro
  iexact Hs

/-- The update of `finish` shoots the token and puts back the claim `G finish` that it finds,
which it cannot unfold. -/
theorem finish_update : cellInv N r .finish ⊢ update r .finish :=
  Lattice.known_intro fun _ _ => finish_valid

theorem copy_valid (N : NSet Name) [InfiniteNames N] :
    cellInv N' r c ⊢ valid r G (.copy N c) := by
  unfold valid post
  iintro #Hinv
  imod cellInv_acc (NSet.subset_univ N') $$ Hinv with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ [$HG]
  · iright; iexact Hs
  iapply cellInv_alloc N
  iframe HG
  iright; iexact Hs

/-- The update of `copy N c` moves the claim `G c` into a fresh cell without running it. -/
theorem copy_update (N : NSet Name) [InfiniteNames N] :
    cellInv N' r c ⊢ update r (.copy N c) :=
  Lattice.known_intro fun _ _ => copy_valid N

/-! ## The closed instance -/

/-- From the pending token, the cell of `finish` is allocated from its own handle, then run. -/
theorem finish_run (r : I) :
    (ownBase .pending : WProp I) ⊢ fupd (.rank (Rank.succ r))
      (dec (cellInterp r (update r))) ⊤ ⊤ (ownBase .shot) := by
  change _ ⊢ fupd _ _ _ _ (post r .finish)
  iintro Hp
  imod cellInv_alloc_self (c := .finish) ⊤ $$ [Hp] with #Hinv
  · iintro #Hinv
    isplitl [Hp]
    · ileft; iexact Hp
    · imodintro
      iapply finish_update $$ Hinv
  iapply cell_run $$ Hinv

theorem finish_adequate {φ : Prop} (h : (ownBase .shot : WProp I) ⊢ ⌜φ⌝) : φ :=
  fupd_soundness trivial ((finish_run Rank.zero).trans (fupd_mono h))

/-! ## What cannot be had -/

/-- A stored claim gives the proof of a claim nothing to run: what is known is valid at the
knowledge where every claim is `True`. -/
theorem update_valid_true : update r c ⊢ valid r (fun _ => iprop(True)) c :=
  Lattice.known_elim_true c

/-! ## At a cut -/

theorem fits_updateAt {u : Claim → WProp I} (hu : FitsAll (Rank.succ r) u) :
    FitsAll (Rank.succ r) (Lattice.knownAt u (valid r)) :=
  fits_knownAt hu fun _ hG => fits_valid hG

theorem cell_runAt {u : Claim → WProp I} :
    cellInv N r c ⊢ fupd (.rank (Rank.succ r))
      (dec (cellInterp r (Lattice.knownAt u (valid r)))) ⊤ ⊤ (post r c) :=
  cell_run_of (Lattice.knownAt_consistent (V := valid r))

end Tests.Model.Foundations.StoredUpdate
end NoStepIndex

end
