module

public import NoStepIndex.Model.Formula.Updates
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Inv.Ordinals
public import NoStepIndex.Tests.Model.Ghost.OneShot

/-! # The world of the stored updates alone

Tests of `Model/Formula/Updates.lean` at a world with one slot of the asks, the stored updates,
and no program. The world is the tower over the ordinals with the one-shot cell; its labels are
the formulas whose nodes are the handles of invariants and whose asks are the stored updates
between two masks, sets of names. The signatures and the theory are those of one fragment alone
(`Model/Formula/Single.lean`, the theory of the family of one validity), and instance search finds
the installation and the preservation of fitting from the instances of the sums and from the
validity of the stored updates. The dispatch law holds by `rfl`, what is known restricts to what
the validity of the stored updates knows, and rank inference sees through the decoder at what is
known, at every pair of masks. The tests hold at every level where the handles are installed, and
the ground level is one.

A stored update is allocated from a real resource: from the pending token, the stored update that
allocates an invariant holding the token is known (`allocCell_known`), and at what is known it
runs, the invariant is opened from the full mask `NSet.univ` and the token is shot
(`allocCell_run`). A known stored update also runs at every generated knowledge, which gives the
consequence of stored updates. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Formula.UpdateWorld
open NoStepIndex.Formula
open Iris Iris.BI Iris.ProofMode ORA
open Ghost (OneShot)
open Ghost.OneShot (tokState tokState_shot)
open Ordinals (Ordinal)

/-! ## The world -/

/-- The node signature: the handles of invariants, at one slot. -/
abbrev nodes : Signature.{1} := Signature.single handles

/-- The ask signature: the stored updates, at one slot. -/
abbrev asks : Signature.{1} := Signature.single updates

/-- The ghost state of the invariants whose labels are the formulas over `nodes` and `asks`. -/
abbrev GF : Type 1 → Type 1 := Over (Form nodes asks) RegF

/-- The propositions: the tower over the ordinals, with the one-shot cell. -/
abbrev WProp : Type 1 := IProp Ordinal.{0} OneShot GF

variable (L : Level nodes asks OneShot GF (0 : Ordinal.{0}))

/-- The theory: the validity of the stored updates alone. -/
abbrev theory : Theory L := (Validities.single (updatesValidity L)).theory

/-- The stored updates are installed in the theory, by the instances of the sums. -/
example : Updates (theory L) := inferInstance

/-- The theory preserves fitting, from the validity of the stored updates. -/
example : (theory L).PreservesFits := inferInstance

variable {L}

/-- What is known, restricted to the stored updates, is what their validity knows. -/
example : restrictLocal (theory L).known = Lattice.known (updatesValidity L).onLocal :=
  (theory L).restrictLocal_known _

/-- The dispatch law at the claim of a stored update, by `rfl`. -/
example (G : L.Know) (E₁ E₂ : NSet Name) (x : L.Fm) :
    (theory L).valid G (Claim.inject (storedUpdateClaim E₁ E₂ x)) =
      L.fupdAt G E₁ E₂ (L.eval G x) :=
  rfl

/-- Rank inference sees through the decoder at what is known. -/
example : DecBelow (L.dec (theory L).known) (Rank.succ 0) := inferInstance

/-- A masked update under the bound of the level, at the decoder at what is known, has the rank
`Rank.succ 0` at every pair of masks: a mask has no rank. -/
example (P : WProp) [HasRank P 0] (E₁ E₂ : NSet Name) :
    HasRank (L.fupdAt (theory L).known E₁ E₂ P) (Rank.succ 0) :=
  inferInstance

/-! ## A stored update from a real resource -/

/-- The native code of the token, pending or shot (`Ghost.OneShot.tokState`). -/
abbrev cell : Code L := Code.native tokState HasRank.fits

variable [Handles L] {N : NSet Name}

/-- The stored update at the full mask that allocates the invariant of the cell in `N`. -/
def allocCell (N : NSet Name) : Code L := Code.storedUpdate NSet.univ NSet.univ (cell.inv N)

/-- The pending token gives the stored update that allocates the invariant holding it: at every
generated knowledge the invariant is allocated at its decoder. -/
theorem allocCell_known (N : NSet Name) [InfiniteNames N] :
    ownBase OneShot.pending ⊢ (allocCell (L := L) N).pred (theory L).known :=
  (theory L).storedUpdate_intro fun G _ => or_intro_l.trans (cell.handle_alloc G N)

/-- At what is known the stored update runs: the invariant is allocated, opened at the decoder at
what is known, and the token in it is shot. -/
theorem allocCell_run (N : NSet Name) [InfiniteNames N] :
    ownBase OneShot.pending ⊢
      L.fupdAt (theory L).known NSet.univ NSet.univ (ownBase OneShot.shot) := by
  iintro Hp
  imod (allocCell_known N).trans ((theory L).storedUpdate_elim _ _ _) $$ Hp with #Hinv
  imod (cell (L := L)).handle_acc (theory L).known (NSet.subset_univ N) $$ Hinv
    with ⟨Htok, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ []
  · iright; iexact Hs
  imodintro
  iexact Hs

/-- Consequence, by the known stored update at every generated knowledge: a known stored update and
a resource give the known stored update of a postcondition that follows from theirs. -/
example {R : WProp} {E₁ E₂ E₃ : NSet Name} {p q : Code L}
    (h : ∀ G, (theory L).Generated G →
      R ∗ p.pred G ⊢ L.fupdAt G E₂ E₃ (q.pred G)) :
    R ∗ (Code.storedUpdate E₁ E₂ p).pred (theory L).known ⊢
      (Code.storedUpdate E₁ E₃ q).pred (theory L).known :=
  (theory L).storedUpdate_intro fun G hG =>
    (sep_mono_right (hG.storedUpdate_le_valid E₁ E₂ p)).trans <|
      fupd_frame_left.trans (fupd_elim (h G hG))

/-! ## A level -/

/-- The ground level of the rank `0`, with the algebra of the handles. -/
abbrev level : Level nodes asks OneShot GF (0 : Ordinal.{0}) :=
  Level.ground fun _ => handlesAlgebra

instance : Handles level := ⟨rfl⟩

/-- Adequacy at the ground level: a pure consequence of the shot token is true. -/
example {φ : Prop} (h : (ownBase OneShot.shot : WProp) ⊢ ⌜φ⌝) : φ :=
  fupd_soundness (b := OneShot.pending) trivial
    ((allocCell_run (L := level) NSet.univ).trans (fupd_mono h))

end Tests.Model.Formula.UpdateWorld
end NoStepIndex

end
