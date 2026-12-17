import NoStepIndex.Model.Formula.Update
import NoStepIndex.Model.Formula.Single
import NoStepIndex.Model.Formula.Invariants
import NoStepIndex.Examples.Model.Ghost.OneShot

/-! # An assembly of stored updates alone

Tests of `Model/Formula/Update.lean` at an assembly with one claim slot, the stored updates, and
no program. The world is the tower over the naturals with the one-shot cell; its labels are the
formulas whose nodes are the handles of invariants and whose asks are the stored updates over the
masks of the rank `0`, each read as itself. The signatures and the theory are those of one
fragment alone (`Model/Formula/Single.lean`); a client writes the installation, and the
preservation of fitting from that of the stored updates. The dispatch law holds by `rfl`, what is
known restricts to what the validity of the stored updates knows, and rank inference sees through
the decoder at what is known. The tests hold at every level where the handles are installed, and
the ground level is one.

A stored update is allocated from a real resource: from the pending token, the stored update that
allocates an invariant holding the token is known (`allocCell_known`), and at what is known it
runs, the invariant is opened and the token is shot (`allocCell_run`). A known stored update also
runs at every generated knowledge, which gives the consequence of stored updates. -/

noncomputable section

namespace NoStepIndex
namespace Formula.UpdateAssembly
open Iris Iris.BI Iris.ProofMode ORA
open Ghost (OneShot)

/-! ## The assembly -/

/-- The node signature: the handles of invariants, at one slot. -/
abbrev nodes : Signature.{0} := Signature.single handles

/-- The mask codes: the masks of the rank `0`. -/
abbrev Mask : Type := MaskAt (0 : Nat)

/-- The ask signature: the stored updates over `Mask`, at one slot. -/
abbrev asks : Signature.{0} := Signature.single (updates Mask)

/-- The ghost state of the invariants whose labels are the formulas over `nodes` and `asks`. -/
abbrev GF : Type → Type := Over (Form nodes asks) RegF

/-- The propositions: the tower over the naturals, with the one-shot cell. -/
abbrev UProp : Type := IProp Nat OneShot GF

/-- The mask codes read as themselves. -/
abbrev masks : MaskMap (0 : Nat) Mask := MaskMap.ground 0

/-- The full mask of the rank `0`. -/
abbrev full : Mask := MaskAt.full 0

variable (L : Level nodes asks OneShot GF (0 : Nat))

/-- The theory: the validity of the stored updates alone. -/
abbrev theory : Theory L := Theory.single (updatesValidity L masks)

instance : Updates (theory L) masks := ⟨inferInstance⟩

instance : (theory L).PreservesFits :=
  Theory.single_preservesFits _ (updatesValidity_preservesFits L masks _)

variable {L}

/-- What is known, restricted to the stored updates, is what their validity knows. -/
example : restrictLocal (theory L).known = Lattice.known (updatesValidity L masks).onLocal :=
  (theory L).restrictLocal_known _

/-- The dispatch law at the claim of a stored update, by `rfl`. -/
example (G : Claim nodes asks (Carrier OneShot GF 0) → UProp) (E₁ E₂ : Mask)
    (p : Form nodes asks (Carrier OneShot GF 0)) :
    (theory L).valid G (Claim.inject (storedUpdateClaim E₁ E₂ p)) =
      fupd L.domain (L.dec G) E₁.val E₂.val (L.eval G p) :=
  rfl

/-- Rank inference sees through the decoder at what is known. -/
example : DecBelow (L.dec (theory L).known) (Rank.succ 0) := inferInstance

example (P : UProp) [HasRank P 0] :
    HasRank (fupd L.domain (L.dec (theory L).known) (masks.read full) (masks.read full) P)
      (Rank.succ 0) :=
  inferInstance

/-! ## A stored update from a real resource -/

/-- The token, pending or shot. -/
abbrev tokState : UProp := iprop(ownBase OneShot.pending ∨ ownBase OneShot.shot)

theorem tokState_shot : tokState ⊢ (|==> ownBase OneShot.shot : UProp) := by
  iintro (Hp | #Hs)
  · iapply ownOf_update OneShot.pending_shot; iexact Hp
  · imodintro; iexact Hs

/-- The native code of the token state. -/
abbrev cell : Code L := Code.native tokState HasRank.fits

variable [Handles L] {N : Name → Prop}

/-- The stored update at the full mask that allocates the invariant of the cell in `N`. -/
def allocCell (N : Name → Prop) : Code L := Code.storedUpdate full full (cell.inv N)

/-- The pending token gives the stored update that allocates the invariant holding it: at every
generated knowledge the invariant is allocated at its decoder. -/
theorem allocCell_known (hN : NSet.Infinite N) :
    ownBase OneShot.pending ⊢ (allocCell (L := L) N).pred (theory L).known :=
  (theory L).storedUpdate_intro fun G _ => or_intro_l.trans (cell.handle_alloc G hN)

/-- At what is known the stored update runs: the invariant is allocated, opened at the decoder at
what is known, and the token in it is shot. -/
theorem allocCell_run (hN : NSet.Infinite N) :
    ownBase OneShot.pending ⊢
      fupd L.domain (L.dec (theory L).known) (masks.read full) (masks.read full)
        (ownBase OneShot.shot) := by
  iintro Hp
  imod (allocCell_known hN).trans ((theory L).storedUpdate_elim _ _ _) $$ Hp with #Hinv
  imod (cell (L := L)).handle_acc (theory L).known (L.nspace_subset_domain _) $$ Hinv
    with ⟨Htok, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ []
  · iright; iexact Hs
  imodintro
  iexact Hs

/-- Consequence, by the known stored update at every generated knowledge: a known stored update and
a resource give the known stored update of a postcondition that follows from theirs. -/
example {R : UProp} {E₁ E₂ E₃ : Mask} {P Q : Code L}
    (h : ∀ G, (theory L).Generated G →
      R ∗ P.pred G ⊢ fupd L.domain (L.dec G) (masks.read E₂) (masks.read E₃) (Q.pred G)) :
    R ∗ (Code.storedUpdate E₁ E₂ P).pred (theory L).known ⊢
      (Code.storedUpdate E₁ E₃ Q).pred (theory L).known :=
  (theory L).storedUpdate_intro fun G hG =>
    (sep_mono_right (hG.storedUpdate_le_valid E₁ E₂ P)).trans <|
      fupd_frame_left.trans (fupd_elim (h G hG))

/-! ## A level -/

/-- The ground level of the rank `0`, with the algebra of the handles. -/
abbrev level : Level nodes asks OneShot GF (0 : Nat) := Level.ground fun _ => handlesAlgebra

instance : Handles level := ⟨⟨rfl⟩⟩

/-- Adequacy at the ground level: a pure consequence of the shot token is true. -/
example {φ : Prop} (h : (ownBase OneShot.shot : UProp) ⊢ ⌜φ⌝) : φ :=
  fupd_soundness (b := OneShot.pending) trivial
    ((allocCell_run (L := level) NSet.infinite_univ).trans (fupd_mono h))

end Formula.UpdateAssembly
end NoStepIndex

end
