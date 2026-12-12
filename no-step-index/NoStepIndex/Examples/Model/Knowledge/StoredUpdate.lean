import NoStepIndex.Model.Tower.Invariants
import NoStepIndex.Model.Knowledge.Tower
import NoStepIndex.Model.Tokens.RegCam

/-! # A stored update: a knowledge that is no judgment, stored at the rank it speaks of

The example of `docs/consistent-knowledge.md`, §2.1 ("What the model gives without a step"), and
the first of the two examples that test the model alone. It mentions no program: its imports
reach the logic, the invariants, the tower and consistent knowledge, and no language, no
judgment and no claims about code.

**What is shown.** The model gives impredicativity by itself. A masked update over the world of
rank `r`, which opens the invariants of rank `r`, is what is known for its validity
(`known`, `NoStepIndex/Model/Knowledge/BIKnowledge.lean`). It is stored in an invariant of rank
`r`, and it opens that invariant when it runs. Whoever takes it out of the invariant, outside the
proofs of claims, runs it. The proof of a claim may hold a stored claim, move it and put it
back, and may not run it. There is no step-index, no later and no step of a program.

**The setting.** Ranks `I` (any `Rank`), a rank `r` and its successor `b = Rank.succ r`.

* The base algebra is the one-shot cell `RCell` (`NoStepIndex/Model/Tokens/RegCam.lean`): a token
  is `pending` (exclusive) or `shot` (persistent), and `pending ~~> shot` (`own_pending_shot`).
* The claims (`Claim`): `finish`, the update that shoots the token, and `copy N c`, the update
  that copies the claim `c` of a slot into a fresh slot in the namespace `N`. Their
  postconditions (`post r`) are `own shot` and the handle of the new slot.
* The application labels (`SlotLabel`) are the slots `slot c`. At a knowledge
  `G : Claim → SProp I`, the slot `slot c` of rank `r` holds the token and the claim
  (`slotDec r G`; at the other ranks it holds `True`, which fits everywhere):

      slot c  ↦  (own pending ∨ own shot) ∗ □ G c

  The token has a fixed meaning. The claim is read by the knowledge.
* The validity (`valid r`) is a masked update over the cut at `b`, at the decoder of the
  knowledge, with the whole cut as its mask, so it may open every invariant of rank `r`:

      valid r G c = fupd (cut b) (dec (slotDec r G)) (cut b) (cut b) (post r c)

  World satisfaction at `dec (slotDec r G)` is on both sides of the wand, so such an update is
  neither monotone nor antitone in its world (`NoStepIndex/Examples/Model/Labels/WorldUpdate.lean`).
  This is the mixed regime: no variance of `valid r` is used anywhere below.
* `update r := known (valid r)`: the stored updates of rank `r`.

**The three points of the note.**

1. *It can be stored.* At a knowledge that fits at `b` the decoder is stratified
   (`stratified_slotDec`), so the validity fits at `b` (`fits_valid`, by `fits_fupd`), so what
   is known fits at `b` (`fits_update`, by `fits_known`). The decoder of `update r` is stratified
   (`stratified_update`), so it is the decoder of a development (`updateGS`), and its slot of rank `r`
   holds the stored update (`dec_slot_update`).
2. *Whoever takes it out can run it.* `slot_run`: from the handle of a slot of `c`, the update of
   `c`, in the world whose decoder is the one of `update r`. The client opens the slot, takes the
   claim, closes the slot, unfolds the claim by `known_elim` and runs it; the update opens the
   slot again. The same holds at any consistent knowledge (`slot_run_of`). `slot_run_copy` runs a
   `copy`, then the claim that it moved.
3. *The condition is on the proof that puts it in.* `finish_update`, by `known_intro` from
   `finish_valid` at every global `G`: the update opens the slot that stores it, shoots the token
   that it finds there, and puts back the claim `G finish` that it finds there, without running
   it. `copy_update`: the update moves the claim `G c` of a slot into a new slot, without running
   it.

**The closed instance** (`main`, at `I := Nat` and `r := 0`). From `own pending`: allocate the
slot of `finish` from a body proved from its own handle (`slotInv_alloc_self` with `finish_update`;
the update is stored at rank `0`, and its proof uses the handle of its invariant, which has rank
`1`), then run the slot as a client:

    own pending ⊢ fupd (cut 1) (dec (slotDec 0 (update 0))) (cut 1) (cut 1) (own shot)

A pure consequence of `own shot` is then true (`main_adequate`, by `fupd_soundness`).

**At a cut** (the last section). The same at what is known in the world closed at any cut `u`
that fits at `b`: it fits at `b` (`fits_updateAt`, by `fits_knownAt`), and whoever takes it out runs
it (`slot_runAt`, by `knownAt_elim`).

**What cannot be had.** An update stored at rank `r` whose own proof runs a stored update of
rank `r` that it finds in an invariant: a claim `relay` whose update opens a slot of `finish` and
runs what it finds there. The proof of a claim is given at every global knowledge `G`, and what
it finds is `G finish`, which unfolds at `update r` (`known_elim`) and not at `G`. The knowledge at
which every claim is `True` is global (the meet of nothing, `Lattice.generated_top`), so what is
known is valid where a slot holds its token and nothing else (`update_valid_true`): a stored claim
gives the proof of a claim nothing to run. The update that runs itself is the first case. It is
allowed by a measure, which is order theory and belongs to the model (the claims ordered by a
well-founded relation, the validity `Lattice.measured`, closed by `Lattice.le_of_le_measured`;
`NoStepIndex/Examples/Model/Knowledge/MeasuredUpdate.lean`), or by a step of a program, the guard
that the program logic adds (`NoStepIndex/ProgramLogic/Knowledge/Claims.lean`). Without either it has to
be refused: an update has no step, and a stored update that runs itself is a circular proof with
nothing between the assumption and its use (`NoStepIndex/Examples/Model/Basics/NegativeFixpoint.lean`).
No negative theorem is proved here.

## What was awkward

* *The decoder at one rank.* The slots carry the knowledge at rank `r` only, by a classical `if`
  on the rank (`slotDec_slot`, `slotDec_self`); the accessor and the allocations are restated
  with the `if` reduced (`slotInv_acc`, `slotInv_alloc`, `slotInv_alloc_self`), and need the
  label functor and the decoder given (`(U := SU)`, `(D := slotDec r G)`), as in
  `NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean`.
* *Definitions in proof-mode goals.* `valid` and `post` are unfolded before `iintro`; a
  postcondition `post r (.copy N c)` is not seen as a handle until it is restated
  (`slot_run_copy`).
* *Numerals for ranks.* `iapply` does not identify `cut (Rank.succ 0)` with `cut 1`; `main` is
  proved at `Rank.succ 0` and closed by `exact`.
* *Two generic facts* are proved here and belong in the library (the last section):
  `pi_top_eq`, the greatest family of propositions is `True` everywhere, and `known_elim_true`,
  what is known is valid at the knowledge where every claim is `True`. -/

noncomputable section

namespace NoStepIndex
namespace StoredUpdate
open Iris Iris.BI Iris.ProofMode ORA

/-! ## Candidates for the library

Two facts on what is known for any validity, with no tower: the greatest family of propositions
is the constant `True` (for `NoStepIndex/Model/Order/Lattice.lean`, next to `pi_bot_eq`), so it
is a global knowledge and what is known is valid at it (for
`NoStepIndex/Model/Knowledge/BIKnowledge.lean`, next to `known_elim`). -/

section Library

variable {PROP : Type _} [BI PROP] {C : Type _}

/-- The greatest family of propositions is the constant `True`. -/
theorem pi_top_eq : (⊤ : C → PROP) = fun _ => iprop(True) :=
  Lattice.le_antisymm (fun _ => true_intro) (Lattice.le_top _)

/-- What is known is valid at the knowledge where every claim is `True`: it is a global knowledge,
the meet of nothing (`Lattice.generated_top`). So a proof of a claim is also a proof at that
knowledge, where a stored claim says nothing. -/
theorem known_elim_true {V : (C → PROP) → C → PROP} (c : C) :
    known V c ⊢ V (fun _ => iprop(True)) c :=
  (pi_top_eq (PROP := PROP) (C := C) ▸ Lattice.generated_top :
    Generated V fun _ => iprop(True)).known_elim c

end Library

/-! ## The setting -/

/-- The claims: what a stored update does. -/
inductive Claim where
  /-- The update that shoots the token of the slot that stores it. -/
  | finish
  /-- The update that copies the claim `c` of a slot into a fresh slot in the namespace `N`. -/
  | copy (N : Name → Prop) (c : Claim)

/-- The application labels: a slot, which holds the token and a claim. -/
inductive SlotLabel where
  /-- The slot of the claim `c`. -/
  | slot (c : Claim)

/-- The application labels of every rank: the slots, whatever the native carrier. -/
abbrev SU : Type → Type := fun _ => SlotLabel

/-- The propositions of the example: the tower at the rank type `I`, over the one-shot cell, with
the slots as application labels. -/
abbrev SProp (I : Type) [Rank I] : Type := IProp I RCell SU

variable {I : Type} [Rank I]

/-- Ownership of the token in the state `t`. -/
abbrev own (t : RCell) : SProp I := Pred.ownM (World.base t)

/-- The token, pending or shot: the part of a slot that has a fixed meaning. -/
abbrev tokState : SProp I := iprop(own .pending ∨ own .shot)

/-- The handle of a slot of the claim `c`: the application label `slot c` at the rank `r`, in the
namespace `N`. -/
abbrev slotInv (N : Name → Prop) (r : I) (c : Claim) : SProp I := invU N r (SlotLabel.slot c)

/-- The postcondition of a claim of rank `r`: the shot token, or the handle of the new slot. -/
def post (r : I) : Claim → SProp I
  | .finish => own .shot
  | .copy N c => slotInv N r c

open Classical in
/-- The interpretation of the slots at the knowledge `G`: a slot of rank `r` holds the token and
its claim read by `G`; a slot of another rank holds `True`. -/
def slotDec (r : I) (G : Claim → SProp I) : (s : I) → SU (Carrier RCell SU s) → SProp I
  | s, .slot c => if s = r then iprop(tokState ∗ □ G c) else iprop(True)

/-- **The validity.** A claim is valid at `G` when its update holds: a masked update over the cut
at `Rank.succ r`, at the decoder of `G`, from the whole cut to the whole cut. -/
def valid (r : I) (G : Claim → SProp I) (c : Claim) : SProp I :=
  fupd (cut (Rank.succ r)) (dec (slotDec r G)) (cut (Rank.succ r)) (cut (Rank.succ r)) (post r c)

/-- **The stored updates of rank `r`**: what is known for the validity. -/
def update (r : I) : Claim → SProp I := known (valid r)

variable {r : I} {G : Claim → SProp I} {c : Claim} {N N' : Name → Prop}

open Classical in
/-- A slot at the rank `s`, by cases on the rank. -/
theorem slotDec_slot (s : I) :
    slotDec r G s (.slot c) = if s = r then iprop(tokState ∗ □ G c) else iprop(True) := rfl

/-- A slot of rank `r` holds the token and its claim read by `G`. -/
theorem slotDec_self : slotDec r G r (.slot c) = iprop(tokState ∗ □ G c) := by
  simp [slotDec_slot]

/-! ## 1. It can be stored -/

/-- Ownership of the token fits at every rank. -/
theorem fits_own (b : I) (t : RCell) : Fits b (own t : SProp I) :=
  fits_ownM (livesBelow_base b t)

/-- The token, pending or shot, fits at every rank. -/
theorem fits_tokState (b : I) : Fits b (tokState : SProp I) :=
  (fits_own b _).or (fits_own b _)

/-- The postconditions of rank `r` fit at `Rank.succ r`: the handle of a slot of rank `r` does. -/
theorem fits_post (r : I) (c : Claim) : Fits (Rank.succ r) (post r c : SProp I) := by
  cases c with
  | finish => exact fits_own _ _
  | copy N c => exact fits_inv (nspace_subset_cut (Rank.lt_succ r))

/-- At a knowledge that fits at `Rank.succ r` the decoder is stratified: a slot of rank `r` holds
what fits at `Rank.succ r`. -/
theorem stratified_slotDec (hG : FitsAll (Rank.succ r) G) : Stratified (slotDec r G) where
  fits s u := by
    cases u with
    | slot c =>
      rw [slotDec_slot]
      split
      · next h => subst h; exact (fits_tokState _).sep (hG c).intuitionistically
      · exact fits_true _

/-- **The validity preserves fitting** at `Rank.succ r`: at a knowledge that fits, world
satisfaction over the cut fits (`fits_wsat`), and so does the update (`fits_fupd`). -/
theorem fits_valid (hG : FitsAll (Rank.succ r) G) : FitsAll (Rank.succ r) (valid r G) := by
  intro c
  haveI := stratified_slotDec hG
  exact fits_fupd (NSet.Subset.refl _) (NSet.Subset.refl _) (fits_post r c)

/-- **What is known fits at `Rank.succ r`** (`fits_known`): a stored update of rank `r` is a
proposition of the rank of the invariants that it opens. -/
theorem fits_update : FitsAll (Rank.succ r) (update r : Claim → SProp I) :=
  fits_known fun _ hG => fits_valid hG

/-- The decoder of the stored updates is stratified. -/
instance stratified_update : Stratified (slotDec r (update r : Claim → SProp I)) :=
  stratified_slotDec fits_update

/-- The decoder of the stored updates is the decoder of a development: an interpretation of the
application labels that is stratified (`stratified_update`). -/
abbrev updateGS (r : I) : InvGS I RCell SU := { interp := slotDec r (update r) }

/-- **A label of rank `r` holds a stored update of rank `r`**: in the world of the stored updates,
the slot of `c` of rank `r` decodes to the token and the stored update of `c`. -/
theorem dec_slot_update :
    dec (slotDec r (update r)) ⟨r, .inr (SlotLabel.slot c)⟩ = iprop(tokState ∗ □ update r c) :=
  slotDec_self

/-! ## The token -/

/-- Shooting the pending token is a frame-preserving update. -/
theorem pending_shot : RCell.pending ~~> RCell.shot := by
  intro n mz h
  cases mz with
  | none => exact RCell.valid_shot_op_of_valid_op (z := RCell.empty) (.inl rfl) h
  | some z => exact RCell.valid_shot_op_of_valid_op (.inl rfl) h

/-- The pending token is shot by a basic update. -/
theorem own_pending_shot : own .pending ⊢ (|==> own .shot : SProp I) :=
  Pred.bupd_ownM_update (World.base_update pending_shot)

/-- The shot token is persistent. -/
instance own_shot_persistent : Persistent (own .shot : SProp I) := Pred.ownM_persistent _

/-- The token, pending or shot, is shot by a basic update. -/
theorem tokState_shot : (tokState : SProp I) ⊢ |==> own .shot := by
  iintro (Hp | #Hs)
  · iapply own_pending_shot; iexact Hp
  · imodintro; iexact Hs

/-! ## Slots -/

/-- The accessor of a slot of rank `r`, at the decoder of any knowledge `G` (`invU_acc`): opening
yields the token and the claim read by `G`. -/
theorem slotInv_acc {E : NSet (IName I)} (hE : NSet.Subset (nspace r N) E) :
    slotInv N r c ⊢ fupd (cut (Rank.succ r)) (dec (slotDec r G)) E (NSet.diff E (nspace r N))
      iprop((tokState ∗ □ G c) ∗ ((tokState ∗ □ G c) -∗
        fupd (cut (Rank.succ r)) (dec (slotDec r G)) (NSet.diff E (nspace r N)) E emp)) := by
  have h := invU_acc (U := SU) (D := slotDec r G) (N := N) (SlotLabel.slot c)
    (nspace_subset_cut (Rank.lt_succ r)) hE
  rwa [slotDec_self] at h

/-- Allocation of a slot of rank `r` from the token and a claim read by `G` (`invU_alloc`). -/
theorem slotInv_alloc {E : NSet (IName I)} (hN : NSet.Infinite N) :
    iprop(tokState ∗ □ G c) ⊢
      fupd (cut (Rank.succ r)) (dec (slotDec r G)) E E (slotInv N r c) := by
  have h := invU_alloc (U := SU) (D := slotDec r G) (E := E) (SlotLabel.slot c) hN
    (nspace_subset_cut (Rank.lt_succ r))
  rwa [slotDec_self] at h

/-- Allocation of a slot of rank `r` from a body that may use the handle of the slot itself
(`invU_alloc_self`). -/
theorem slotInv_alloc_self {E : NSet (IName I)} (hN : NSet.Infinite N) :
    (slotInv N r c -∗ iprop(tokState ∗ □ G c)) ⊢
      fupd (cut (Rank.succ r)) (dec (slotDec r G)) E E (slotInv N r c) := by
  have h := invU_alloc_self (U := SU) (D := slotDec r G) (E := E) (SlotLabel.slot c) hN
    (nspace_subset_cut (Rank.lt_succ r))
  rwa [slotDec_self] at h

/-! ## 2. Whoever takes it out can run it -/

/-- **The client, at any consistent knowledge `K`.** Open the slot of `c`, take the claim `K c`,
close the slot, unfold the claim by consistency and run the update, which may open the slot
again. -/
theorem slot_run_of {K : Claim → SProp I} (hK : ∀ c, K c ⊢ valid r K c) :
    slotInv N r c ⊢ valid r K c := by
  iintro #Hinv
  have hrun := hK c
  unfold valid at hrun ⊢
  imod slotInv_acc (G := K) (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv
    with ⟨⟨Htok, #HK⟩, Hclose⟩
  imod Hclose $$ [Htok]
  · isplitl [Htok]
    · iexact Htok
    · iexact HK
  iapply hrun
  iexact HK

/-- **Whoever takes a stored update out runs it.** In the world of the stored updates of rank
`r`, the handle of a slot of `c` gives the update of `c` (`known_elim`). There is no condition on
the client. -/
theorem slot_run :
    slotInv N r c ⊢ fupd (cut (Rank.succ r)) (dec (slotDec r (update r)))
      (cut (Rank.succ r)) (cut (Rank.succ r)) (post r c) :=
  slot_run_of known_elim

/-- The client runs a `copy`, takes the claim out of the new slot and runs it. -/
theorem slot_run_copy :
    slotInv N' r (.copy N c) ⊢ fupd (cut (Rank.succ r)) (dec (slotDec r (update r)))
      (cut (Rank.succ r)) (cut (Rank.succ r)) (post r c) := by
  have hcopy : slotInv N' r (.copy N c) ⊢ fupd (cut (Rank.succ r)) (dec (slotDec r (update r)))
      (cut (Rank.succ r)) (cut (Rank.succ r)) (slotInv N r c) := slot_run
  iintro #Hinv
  imod hcopy $$ Hinv with #Hnew
  iapply slot_run
  iexact Hnew

/-! ## 3. The condition is on the proof that puts it in -/

/-- **The update `finish` is valid at every knowledge.** It opens the slot that stores it, shoots
the token that it finds there, which has a fixed meaning, and puts back the claim `G finish` that
it finds there, which it cannot unfold. -/
theorem finish_valid : slotInv N r .finish ⊢ valid r G .finish := by
  unfold valid post
  iintro #Hinv
  imod slotInv_acc (G := G) (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv
    with ⟨⟨Htok, #HG⟩, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ []
  · isplitl []
    · iright; iexact Hs
    · iexact HG
  imodintro
  iexact Hs

/-- **`finish` is a stored update** (`known_intro`), from the handle of a slot of `finish`: the
proof is parametric in the global knowledge. -/
theorem finish_update : slotInv N r .finish ⊢ update r .finish :=
  known_intro fun _ _ => finish_valid

/-- **The update `copy N c` is valid at every knowledge.** It opens a slot of `c`, shoots its
token, takes the claim `G c` and puts it back, and allocates a new slot of `c` in `N` that holds
the shot token and the same claim: it moves `G c` without running it. -/
theorem copy_valid (hN : NSet.Infinite N) : slotInv N' r c ⊢ valid r G (.copy N c) := by
  unfold valid post
  iintro #Hinv
  imod slotInv_acc (G := G) (nspace_subset_cut (Rank.lt_succ r)) $$ Hinv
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

/-- **`copy N c` is a stored update** (`known_intro`), from the handle of a slot of `c`. -/
theorem copy_update (hN : NSet.Infinite N) : slotInv N' r c ⊢ update r (.copy N c) :=
  known_intro fun _ _ => copy_valid hN

/-! ## The closed instance -/

/-- **The stored update, run.** At `I := Nat` and `r := 0`, from the pending token: allocate the
slot of `finish` at rank `0`, whose body holds the stored update proved from the handle of that
slot (`finish_update`), then take the update out of the slot and run it (`slot_run`). The update
opens the slot that stores it and shoots the token. -/
theorem main :
    (own .pending : SProp Nat) ⊢
      fupd (cut 1) (dec (slotDec 0 (update 0))) (cut 1) (cut 1) (own .shot) := by
  have h : (own .pending : SProp Nat) ⊢ fupd (cut (Rank.succ 0)) (dec (slotDec 0 (update 0)))
      (cut (Rank.succ 0)) (cut (Rank.succ 0)) (post 0 .finish) := by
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
  exact h

/-- **Adequacy of the closed instance**: a pure consequence of the shot token is true
(`fupd_soundness`, from the valid pending token). -/
theorem main_adequate {φ : Prop} (h : (own .shot : SProp Nat) ⊢ ⌜φ⌝) : φ :=
  fupd_soundness (b := RCell.pending) trivial (main.trans (fupd_mono h))

/-! ## What cannot be had -/

/-- **A stored claim gives the proof of a claim nothing to run.** What is known is valid at the
knowledge where every claim is `True` (`known_elim_true`): in the world where a slot holds its
token and nothing else. -/
theorem update_valid_true : update r c ⊢ valid r (fun _ => iprop(True)) c :=
  known_elim_true c

/-- At the knowledge where every claim is `True`, a slot of rank `r` holds its token and
nothing else. -/
theorem slotDec_true :
    slotDec r (fun _ => iprop(True)) r (.slot c) = iprop(tokState ∗ □ (True : SProp I)) :=
  slotDec_self

/-! ## At a cut -/

/-- **What is known at a cut can be stored** (`fits_knownAt`): for a cut that fits at
`Rank.succ r`, what is known in the world closed at it fits at `Rank.succ r`. -/
theorem fits_updateAt {u : Claim → SProp I} (hu : FitsAll (Rank.succ r) u) :
    FitsAll (Rank.succ r) (knownAt u (valid r)) :=
  fits_knownAt hu fun _ hG => fits_valid hG

/-- **Whoever takes it out runs it, at a cut** (`knownAt_elim`). -/
theorem slot_runAt {u : Claim → SProp I} :
    slotInv N r c ⊢ fupd (cut (Rank.succ r)) (dec (slotDec r (knownAt u (valid r))))
      (cut (Rank.succ r)) (cut (Rank.succ r)) (post r c) :=
  slot_run_of knownAt_elim

end StoredUpdate
end NoStepIndex

end
