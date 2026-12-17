module

public import NoStepIndex.Examples.Model.Formula.UpdateWorld

/-! # A third party's fragment beside the stored updates

A library written by a third party over the formula layer, with no program, and a world that
installs it beside the stored updates of `Model/Formula/Update.lean`. The library is what an author
writes: a fragment (`holds`, one operation with one child), the local claim of a code and its
smart constructor (`holdsClaim`, `holdsCode`), a validity (`holdsValidity`: the reading of the
child), an installation class (`Holds`), the proof that the validity preserves fitting
(`holdsValidity_preservesFits`), and the introduction and elimination lemmas at the known claim
(`holds_intro`, `holds_elim`), all over every signature pair, every level and every theory where it
is installed; nothing in the shared reader changes. Up to its operation and position, a claim that
a formula holds is knowledge indexed by a formula.

The world has two slots of the asks, the stored updates and the claims that a formula holds, at the
rank `0` of the ordinals. It writes the slot type, the table of validities, the slots of the
fragments `⟨slot, rfl⟩`, the installations `⟨⟨rfl⟩⟩` and the instance that the theory preserves
fitting, by cases on the slot. A lemma proved once over every theory where the stored updates are
installed (`storedUpdate_seq`) is used at this world and at the world of the stored updates alone
(`Examples/Model/Formula/UpdateWorld.lean`), and the claims of the two libraries nest in both
directions. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.ThirdParty
open Iris Iris.BI ORA
open Ordinals

universe u v x

/-! ## The library of a third party -/

/-- The operation of the claim that a formula holds. -/
inductive HoldsOp : Type x where
  /-- The child holds. -/
  | holds

/-- The fragment of the claims that a formula holds: one operation, with one child. -/
abbrev holds : Fragment.{x} := ⟨HoldsOp, fun _ _ => PUnit⟩

section Library
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-- The validity of the claims that a formula holds: valid at a knowledge where the formula reads.
The injection is not used. -/
def holdsValidity (L : Level S A B GF r) : Validity L holds where
  valid _ G a := L.eval G (a.kids ⟨⟩)

/-- The validity preserves fitting at `Rank.succ r`, with every injection: the reading does. -/
theorem holdsValidity_preservesFits (L : Level S A B GF r) (ι : Local holds → Cl) :
    (holdsValidity L).PreservesFits ι :=
  fun _ hG a => L.fits_eval hG (a.kids ⟨⟩)

/-- The claims that a formula holds are installed in the theory `T`. -/
class Holds {L : Level S A B GF r} (T : Theory L) [FragmentIn holds A] : Prop where
  /-- The validity is installed in the theory. -/
  installed : ValidityIn T (holdsValidity L)

attribute [instance] Holds.installed

/-- The local claim that the code `p` holds: the claim keeps the formula, the code its meaning. -/
abbrev holdsClaim {L : Level S A B GF r} (p : Code L) : Local holds := ⟨.holds, fun _ => p.form⟩

/-- The code of the claim that the code `p` holds. -/
abbrev holdsCode {L : Level S A B GF r} [FragmentIn holds A] (p : Code L) : Code L :=
  Code.ofClaim (holdsClaim p)

variable {L : Level S A B GF r} (T : Theory L) [FragmentIn holds A] [Holds T]

/-- Introduction: the claim that `p` holds is known from `R` when `R` gives the meaning of `p` at
every generated knowledge. -/
theorem holds_intro {R : IProp I B GF} {p : Code L} (h : ∀ G, T.Generated G → R ⊢ p.pred G) :
    R ⊢ T.known (holdsClaim p) :=
  T.known_inject_intro (holdsValidity L) fun G hG => by
    change R ⊢ L.eval G p.form
    rw [p.read]
    exact h G hG

/-- Elimination: a known claim that `p` holds gives the meaning of `p` at what is known. -/
theorem holds_elim (p : Code L) : T.known (holdsClaim p) ⊢ p.pred T.known := by
  rw [← p.read]
  exact T.known_inject_elim (holdsValidity L) (holdsClaim p)

end Library

/-! ## A lemma over every theory with the stored updates -/

section Seq
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}
  {M : Type (max u v)} {L : Level S A B GF r}

/-- A known stored update whose postcondition is a stored update runs both in turn, at what is
known. -/
theorem storedUpdate_seq (T : Theory L) (masks : MaskMap r M) [FragmentIn (updates M) A]
    [Updates T masks] (E₁ E₂ E₃ : M) (p : Code L) :
    (Code.storedUpdate E₁ E₂ (Code.storedUpdate E₂ E₃ p)).pred T.known ⊢
      fupd L.domain (L.dec T.known) (masks.read E₁) (masks.read E₃) (p.pred T.known) :=
  (T.storedUpdate_elim E₁ E₂ _).trans (fupd_elim (T.storedUpdate_elim E₂ E₃ p))

end Seq

/-! ## At the world of the stored updates alone -/

section Alone
open UpdateWorld
variable {L : Level nodes asks Ghost.OneShot UpdateWorld.GF 0} [Handles L] {N : Name → Prop}

example :
    (Code.storedUpdate full full (allocCell (L := L) N)).pred (theory L).known ⊢
      fupd L.domain (L.dec (theory L).known) (masks.read full) (masks.read full)
        ((cell (L := L)).handle N) :=
  storedUpdate_seq (theory L) masks full full full _

end Alone

/-! ## A world with two slots of the asks -/

/-- The mask codes: the masks of the rank `0` of the ordinals. -/
abbrev Mask : Type 1 := MaskAt (0 : Ordinal.{0})

/-- The slots of the asks. -/
inductive AskSlot where
  /-- The stored updates. -/
  | update
  /-- The claims that a formula holds. -/
  | holds

/-- The fragment at each slot of the asks. -/
def askParts : AskSlot → Fragment.{1}
  | .update => updates Mask
  | .holds => holds

/-- The ask signature. -/
abbrev asks : Signature.{1} := ⟨AskSlot, askParts⟩

/-- The node signature: no node. -/
abbrev nodes : Signature.{1} := ⟨Empty, nofun⟩

/-- The ghost state of the invariants whose labels are the formulas over `nodes` and `asks`. -/
abbrev GF : Type 1 → Type 1 := Over (Form nodes asks) RegF

/-- The mask codes read as themselves. -/
abbrev masks : MaskMap (0 : Ordinal.{0}) Mask := MaskMap.ground 0

/-- The full mask of the rank `0`. -/
abbrev full : Mask := MaskAt.full 0

instance : FragmentIn (updates Mask) asks := ⟨.update, rfl⟩

instance : FragmentIn holds asks := ⟨.holds, rfl⟩

variable (L : Level nodes asks Unit GF (0 : Ordinal.{0}))

/-- The validity at each slot of the asks. -/
def validity : (i : AskSlot) → Validity L (asks.part i)
  | .update => updatesValidity L masks
  | .holds => holdsValidity L

/-- The theory of the two libraries. -/
def theory : Theory L := ⟨validity L⟩

instance : Updates (theory L) masks := ⟨⟨rfl⟩⟩

instance : Holds (theory L) := ⟨⟨rfl⟩⟩

instance : (theory L).PreservesFits where
  validity_preservesFits
    | .update => updatesValidity_preservesFits L masks _
    | .holds => holdsValidity_preservesFits L _

variable {L}

/-- Rank inference sees through the decoder at what is known. -/
example : DecBelow (L.dec (theory L).known) (Rank.succ 0) := inferInstance

/-- The lemma over every theory with the stored updates, at this world; a stored update of a
stored update of a claim that `p` holds gives `p` at what is known. -/
example (p : Code L) :
    (Code.storedUpdate full full (Code.storedUpdate full full (holdsCode p))).pred
        (theory L).known ⊢
      fupd L.domain (L.dec (theory L).known) (masks.read full) (masks.read full)
        (p.pred (theory L).known) :=
  (storedUpdate_seq (theory L) masks full full full _).trans (fupd_mono (holds_elim _ p))

/-- The claims nest the other way: a known claim that a stored update holds gives the stored update
at what is known. -/
example (E₁ E₂ : Mask) (p : Code L) :
    (holdsCode (Code.storedUpdate E₁ E₂ p)).pred (theory L).known ⊢
      fupd L.domain (L.dec (theory L).known) (masks.read E₁) (masks.read E₂)
        (p.pred (theory L).known) :=
  (holds_elim _ _).trans ((theory L).storedUpdate_elim E₁ E₂ p)

/-- A known claim of the other library gives the known stored update of its code at equal masks. -/
example (p : Code L) :
    (holdsCode p).pred (theory L).known ⊢
      (Code.storedUpdate full full (holdsCode p)).pred (theory L).known :=
  (theory L).storedUpdate_of_known full _

/-- A proposition of the rank `0` holds at every knowledge, so the claim that its native code
holds is known, and so is the stored update of that claim. -/
example (R : IProp Ordinal.{0} Unit GF) [HasRank R 0] :
    R ⊢ (Code.storedUpdate full full (holdsCode (Code.native (L := L) R HasRank.fits))).pred
      (theory L).known :=
  (holds_intro (theory L) fun _ _ => .rfl).trans ((theory L).storedUpdate_of_known full _)

end Formula.ThirdParty
end NoStepIndex

end
