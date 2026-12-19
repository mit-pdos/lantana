module

public import NoStepIndex.Model.Formula.Updates
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Inv.Ordinals
public import NoStepIndex.Tests.Model.Ghost.OneShot

/-! # The world of the stored updates alone

The stored updates of `Model/Formula/Updates.lean` as the one fragment of the asks: instance
search finds the installation, the dispatch law holds by `rfl`, and the pending token gives a known
stored update that allocates an invariant of the token; it runs, and shoots the token
(`allocCell_run`). -/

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

/-- A masked update at the decoder at what is known has the rank `Rank.succ 0`: a mask has none. -/
example (P : WProp) [HasRank P 0] (E₁ E₂ : NSet Name) :
    HasRank (L.fupdAt (theory L).known E₁ E₂ P) (Rank.succ 0) :=
  inferInstance

/-! ## A stored update from a real resource -/

/-- The native code of the token, pending or shot (`Ghost.OneShot.tokState`). -/
abbrev cell : Code L := Code.native tokState HasRank.fits

variable [Handles L] {N : NSet Name}

/-- The stored update at the full mask that allocates the invariant of the cell in `N`. -/
def allocCell (N : NSet Name) : Code L := Code.storedUpdate ⊤ ⊤ (cell.inv N)

theorem allocCell_known (N : NSet Name) [InfiniteNames N] :
    ownBase OneShot.pending ⊢ (allocCell (L := L) N).pred (theory L).known :=
  (theory L).storedUpdate_intro fun G _ => or_intro_l.trans (cell.handle_alloc G N)

theorem allocCell_run (N : NSet Name) [InfiniteNames N] :
    ownBase OneShot.pending ⊢
      L.fupdAt (theory L).known ⊤ ⊤ (ownBase OneShot.shot) := by
  iintro Hp
  imod (allocCell_known N).trans ((theory L).storedUpdate_elim _ _ _) $$ Hp with #Hinv
  imod (cell (L := L)).handle_acc (theory L).known (NSet.subset_univ N) $$ Hinv
    with ⟨Htok, Hclose⟩
  imod tokState_shot $$ Htok with #Hs
  imod Hclose $$ []
  · iright; iexact Hs
  imodintro
  iexact Hs

/-- Consequence of stored updates, from the known stored update at every generated knowledge. -/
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
    ((allocCell_run (L := level) ⊤).trans (fupd_mono h))

end Tests.Model.Formula.UpdateWorld
end NoStepIndex

end
