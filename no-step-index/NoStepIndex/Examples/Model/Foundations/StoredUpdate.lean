module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Combined.KnownFits
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.Examples.Model.Ghost.OneShot
public import NoStepIndex.Examples.Model.Ranks.Naturals

/-! # A stored update, at the rank it speaks of

The two foundations combined in the model, with no program (`docs/consistent-knowledge.md`
§2.1). A masked update over the names below `b = Rank.succ r`, which may open every invariant of
rank `r`, is what is known for its validity (`valid r`, `update r`). It is stored in a slot of
rank `r` next to a one-shot token:

    slot c  ↦  (ownBase pending ∨ ownBase shot) ∗ □ G c

The validity is neither monotone nor antitone (`Examples/Model/Limits/WorldUpdate.lean`); no
variance of it is used. The update can be stored (`fits_update`, by `fits_known`); whoever takes
it out runs it (`slot_run`); its own proof may move a stored claim but not run it
(`finish_update`, `copy_update`), because the knowledge at which every claim is `True` is
generated (`update_valid_true`). The closed instance at rank `0` allocates the slot from its own
handle and runs it (`finish_run`); the last section does the same at a cut. An update whose proof
runs a stored update of its own rank needs a measure or a step of a program; no negative theorem
is proved here.

Main statements: `fits_update`, `slot_run`, `finish_update`, `finish_adequate`, `slot_runAt`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Foundations.StoredUpdate
open Iris Iris.BI Iris.ProofMode ORA
open Ghost (OneShot)

/-! ## The setting -/

/-- The claims: what a stored update does. -/
inductive Claim where
  /-- The update that shoots the token of the slot that stores it. -/
  | finish
  /-- The update that copies the claim `c` of a slot into a fresh slot in the namespace `N`. -/
  | copy (N : Name → Prop) (c : Claim)

/-- The labels: the labels of every rank are the slots, whatever the carrier, and there is no
native label. A slot holds the token and a claim. -/
inductive SlotU (_ : Type) where
  /-- The slot of the claim `c`. -/
  | slot (c : Claim)

/-- The propositions of the example: the tower at the rank type `I`, over the one-shot cell, with
the ghost state of invariants whose labels are the slots. -/
abbrev WProp (I : Type) [Rank I] : Type := IProp I OneShot (Over SlotU RegF)

variable {I : Type} [Rank I]

/-- The token, pending or shot: the part of a slot that does not depend on the knowledge. -/
abbrev tokState : WProp I := iprop(ownBase .pending ∨ ownBase .shot)

/-- The handle of a slot of the claim `c`: the invariant of the label `slot c` at the rank `r`, in
the namespace `N`. -/
abbrev slotInv (N : Name → Prop) (r : I) (c : Claim) : WProp I := invAt N r (SlotU.slot c)

/-- The postcondition of a claim of rank `r`: the shot token, or the handle of the fresh slot. -/
def post (r : I) : Claim → WProp I
  | .finish => ownBase .shot
  | .copy N c => slotInv N r c

open Classical in
/-- The interpretation of the slots at the knowledge `G`: a slot of rank `r` holds the token and
its claim read by `G`; a slot of another rank holds `True`. -/
def slotInterp (r : I) (G : Claim → WProp I) :
    (s : I) → LabelAt OneShot (Over SlotU RegF) SlotU s → WProp I
  | s, .slot c => if s = r then iprop(tokState ∗ □ G c) else iprop(True)

/-- The validity: a claim is valid at `G` when its update holds, a masked update over the names
below `Rank.succ r`, at the decoder of `G`, with all those names as both its masks. -/
def valid (r : I) (G : Claim → WProp I) (c : Claim) : WProp I :=
  fupd (below (Rank.succ r)) (dec (slotInterp r G)) (below (Rank.succ r)) (below (Rank.succ r))
    (post r c)

/-- The stored updates of rank `r`: what is known for the validity. -/
def update (r : I) : Claim → WProp I := Lattice.known (valid r)

variable {r : I} {G : Claim → WProp I} {c : Claim} {N N' : Name → Prop}

open Classical in
theorem slotInterp_slot (s : I) :
    slotInterp r G s (.slot c) = if s = r then iprop(tokState ∗ □ G c) else iprop(True) := rfl

theorem slotInterp_self : slotInterp r G r (.slot c) = iprop(tokState ∗ □ G c) := by
  simp [slotInterp_slot]

/-! ## 1. It can be stored -/

theorem fits_ownBase (b : I) (a : OneShot) : Fits b (ownBase a : WProp I) :=
  fits_ownM (livesBelow_base b a)

theorem fits_tokState (b : I) : Fits b (tokState : WProp I) :=
  (fits_ownBase b _).or (fits_ownBase b _)

theorem fits_post (r : I) (c : Claim) : Fits (Rank.succ r) (post r c : WProp I) := by
  cases c with
  | finish => exact fits_ownBase _ _
  | copy N c => exact fits_inv (nspace_subset_below (Rank.lt_succ r))

theorem slotInterp_stratified (hG : FitsAll (Rank.succ r) G) : Stratified (slotInterp r G) where
  fits s x := by
    cases x with
    | slot c =>
      rw [slotInterp_slot]
      split
      · next h => subst h; exact (fits_tokState _).sep (hG c).intuitionistically
      · exact fits_true _

theorem fits_valid (hG : FitsAll (Rank.succ r) G) : FitsAll (Rank.succ r) (valid r G) := by
  intro c
  haveI := slotInterp_stratified hG
  exact fits_fupd (NSet.Subset.refl _) (NSet.Subset.refl _) (fits_post r c)

/-- What is known fits at `Rank.succ r` (`fits_known`): a stored update of rank `r` is a
proposition of the rank of the invariants that it opens. -/
theorem fits_update : FitsAll (Rank.succ r) (update r : Claim → WProp I) :=
  fits_known fun _ hG => fits_valid hG

/-- The interpretation at the stored updates is stratified. -/
instance slotInterp_update_stratified : Stratified (slotInterp r (update r : Claim → WProp I)) :=
  slotInterp_stratified fits_update

/-! ## The token -/

theorem ownBase_pending_shot : ownBase .pending ⊢ (|==> ownBase .shot : WProp I) :=
  ownOf_update OneShot.pending_shot

/-- The shot token is persistent. -/
instance ownBase_shot_persistent : Persistent (ownBase .shot : WProp I) := inferInstance

theorem tokState_shot : (tokState : WProp I) ⊢ |==> ownBase .shot := by
  iintro (Hp | #Hs)
  · iapply ownBase_pending_shot; iexact Hp
  · imodintro; iexact Hs

/-! ## Slots -/

theorem slotInv_acc {E : NSet (IName I)} (hE : NSet.Subset (nspace r N) E) :
    slotInv N r c ⊢ fupd (below (Rank.succ r)) (dec (slotInterp r G)) E (NSet.diff E (nspace r N))
      iprop((tokState ∗ □ G c) ∗ ((tokState ∗ □ G c) -∗
        fupd (below (Rank.succ r)) (dec (slotInterp r G)) (NSet.diff E (nspace r N)) E emp)) :=
  slotInterp_self (G := G) ▸ invAt_acc _ (nspace_subset_below (Rank.lt_succ r)) hE

theorem slotInv_alloc {E : NSet (IName I)} (hN : NSet.Infinite N) :
    iprop(tokState ∗ □ G c) ⊢
      fupd (below (Rank.succ r)) (dec (slotInterp r G)) E E (slotInv N r c) :=
  slotInterp_self (G := G) ▸ invAt_alloc _ hN (nspace_subset_below (Rank.lt_succ r))

/-- Allocation of a slot of rank `r` from a body that may use the handle of the slot itself
(`invAt_alloc_self`). -/
theorem slotInv_alloc_self {E : NSet (IName I)} (hN : NSet.Infinite N) :
    (slotInv N r c -∗ iprop(tokState ∗ □ G c)) ⊢
      fupd (below (Rank.succ r)) (dec (slotInterp r G)) E E (slotInv N r c) :=
  slotInterp_self (G := G) ▸ invAt_alloc_self _ hN (nspace_subset_below (Rank.lt_succ r))

/-! ## 2. Whoever takes it out can run it -/

theorem slot_run_of (hG : ∀ c, G c ⊢ valid r G c) : slotInv N r c ⊢ valid r G c := by
  iintro #Hinv
  have hrun := hG c
  unfold valid at hrun ⊢
  imod slotInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r)) $$ Hinv
    with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod Hclose $$ [Htok]
  · isplitl [Htok]
    · iexact Htok
    · iexact HG
  iapply hrun
  iexact HG

/-- Whoever takes a stored update out runs it: at the decoder of the stored updates of rank `r`,
the handle of a slot of `c` gives the update of `c` (`Lattice.known_consistent`), with no
condition on the client. -/
theorem slot_run :
    slotInv N r c ⊢ fupd (below (Rank.succ r)) (dec (slotInterp r (update r)))
      (below (Rank.succ r)) (below (Rank.succ r)) (post r c) :=
  slot_run_of (Lattice.known_consistent (V := valid r))

theorem slot_run_copy :
    slotInv N' r (.copy N c) ⊢ fupd (below (Rank.succ r)) (dec (slotInterp r (update r)))
      (below (Rank.succ r)) (below (Rank.succ r)) (post r c) :=
  (slot_run (c := .copy N c)).trans ((fupd_mono slot_run).trans fupd_trans)

/-! ## 3. The condition is on the proof that puts it in -/

theorem finish_valid : slotInv N r .finish ⊢ valid r G .finish := by
  unfold valid post
  iintro #Hinv
  imod slotInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r)) $$ Hinv
    with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ []
  · isplitl []
    · iright; iexact Hs
    · iexact HG
  imodintro
  iexact Hs

/-- `finish` is a stored update, from the handle of a slot of `finish`: its update shoots the
token of that slot and puts back the claim `G finish` that it finds there, which it cannot
unfold. -/
theorem finish_update : slotInv N r .finish ⊢ update r .finish :=
  Lattice.known_intro fun _ _ => finish_valid

theorem copy_valid (hN : NSet.Infinite N) : slotInv N' r c ⊢ valid r G (.copy N c) := by
  unfold valid post
  iintro #Hinv
  imod slotInv_acc (G := G) (nspace_subset_below (Rank.lt_succ r)) $$ Hinv
    with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ []
  · isplitl []
    · iright; iexact Hs
    · iexact HG
  iapply slotInv_alloc hN
  isplitl []
  · iright; iexact Hs
  · iexact HG

/-- `copy N c` is a stored update: it moves the claim `G c` into a fresh slot without running
it. -/
theorem copy_update (hN : NSet.Infinite N) : slotInv N' r c ⊢ update r (.copy N c) :=
  Lattice.known_intro fun _ _ => copy_valid hN

/-! ## The closed instance -/

/-- The stored update, run: from the pending token, allocate the slot of `finish` at rank `0`
from a body proved from its own handle (`finish_update`, a handle of rank `1`), then take the
update out and run it (`slot_run`). -/
theorem finish_run :
    (ownBase .pending : WProp Nat) ⊢
      fupd (below 1) (dec (slotInterp 0 (update 0))) (below 1) (below 1) (ownBase .shot) := by
  change _ ⊢ fupd (below (Rank.succ 0)) _ (below (Rank.succ 0)) (below (Rank.succ 0))
    (post 0 .finish)
  iintro Hp
  imod slotInv_alloc_self (G := update 0) (N := fun _ => True) (r := (0 : Nat)) (c := .finish)
    NSet.infinite_univ $$ [Hp] with #Hinv
  · iintro #Hinv
    isplitl [Hp]
    · ileft; iexact Hp
    · imodintro
      iapply finish_update
      iexact Hinv
  iapply slot_run
  iexact Hinv

/-- Adequacy of the closed instance: a pure consequence of the shot token is true
(`fupd_soundness`). -/
theorem finish_adequate {φ : Prop} (h : (ownBase .shot : WProp Nat) ⊢ ⌜φ⌝) : φ :=
  fupd_soundness (b := OneShot.pending) trivial (finish_run.trans (fupd_mono h))

/-! ## What cannot be had -/

/-- A stored claim gives the proof of a claim nothing to run: what is known is valid at the
knowledge where every claim is `True` (`Lattice.known_elim_true`), where a slot holds its token and
nothing else. -/
theorem update_valid_true : update r c ⊢ valid r (fun _ => iprop(True)) c :=
  Lattice.known_elim_true c

theorem slotInterp_true :
    slotInterp r (fun _ => iprop(True)) r (.slot c) = iprop(tokState ∗ □ (True : WProp I)) :=
  slotInterp_self

/-! ## At a cut -/

theorem fits_updateAt {u : Claim → WProp I} (hu : FitsAll (Rank.succ r) u) :
    FitsAll (Rank.succ r) (Lattice.knownAt u (valid r)) :=
  fits_knownAt hu fun _ hG => fits_valid hG

/-- Whoever takes it out runs it, at a cut (`Lattice.knownAt_consistent`). -/
theorem slot_runAt {u : Claim → WProp I} :
    slotInv N r c ⊢ fupd (below (Rank.succ r)) (dec (slotInterp r (Lattice.knownAt u (valid r))))
      (below (Rank.succ r)) (below (Rank.succ r)) (post r c) :=
  slot_run_of (Lattice.knownAt_consistent (V := valid r))

end Foundations.StoredUpdate
end NoStepIndex

end
