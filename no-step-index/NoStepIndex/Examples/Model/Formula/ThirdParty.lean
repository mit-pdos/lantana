module

public import NoStepIndex.Examples.Model.Formula.UpdateWorld
public import NoStepIndex.Examples.Model.Formula.TruthLibrary

/-! # A third party's library beside the stored updates

A world that installs the third party's library of `TruthLibrary.lean`, the claims that a formula
is true, beside the stored updates of `Lib/Update.lean`, at the rank `0` of the ordinals, with no
program. A lemma proved once over every theory where the stored updates are installed
(`storedUpdate_seq`) is used at this world and at the world of the stored updates alone
(`Examples/Model/Formula/UpdateWorld.lean`), and the claims of the two libraries nest in both
directions. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.ThirdParty
open Iris Iris.BI ORA
open Ordinals
open Formula.TruthLibrary

universe u v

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
  /-- The claims that a formula is true. -/
  | truth

/-- The fragment at each slot of the asks. -/
def askParts : AskSlot → Fragment.{1}
  | .update => updates Mask
  | .truth => truth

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

instance : FragmentIn truth asks := ⟨.truth, rfl⟩

variable (L : Level nodes asks Unit GF (0 : Ordinal.{0}))

/-- The validity at each slot of the asks. -/
def validity : (i : AskSlot) → Validity L (asks.part i)
  | .update => updatesValidity L masks
  | .truth => truthValidity L

/-- The theory of the two libraries. -/
def theory : Theory L := ⟨validity L⟩

instance : Updates (theory L) masks := ⟨⟨rfl⟩⟩

instance : Truth (theory L) := ⟨⟨rfl⟩⟩

instance : (theory L).PreservesFits where
  validity_preservesFits
    | .update => updatesValidity_preservesFits L masks _
    | .truth => truthValidity_preservesFits L _

variable {L}

/-- Rank inference sees through the decoder at what is known. -/
example : DecBelow (L.dec (theory L).known) (Rank.succ 0) := inferInstance

/-- The lemma over every theory with the stored updates, at this world; a stored update of a
stored update of a claim that `p` is true gives `p` at what is known. -/
example (p : Code L) :
    (Code.storedUpdate full full (Code.storedUpdate full full (truthCode p))).pred
        (theory L).known ⊢
      fupd L.domain (L.dec (theory L).known) (masks.read full) (masks.read full)
        (p.pred (theory L).known) :=
  (storedUpdate_seq (theory L) masks full full full _).trans (fupd_mono (truth_elim _ p))

/-- The claims nest the other way: a known claim that a stored update is true gives the stored
update at what is known. -/
example (E₁ E₂ : Mask) (p : Code L) :
    (truthCode (Code.storedUpdate E₁ E₂ p)).pred (theory L).known ⊢
      fupd L.domain (L.dec (theory L).known) (masks.read E₁) (masks.read E₂)
        (p.pred (theory L).known) :=
  (truth_elim _ _).trans ((theory L).storedUpdate_elim E₁ E₂ p)

/-- A known claim of the other library gives the known stored update of its code at equal masks. -/
example (p : Code L) :
    (truthCode p).pred (theory L).known ⊢
      (Code.storedUpdate full full (truthCode p)).pred (theory L).known :=
  (theory L).storedUpdate_of_known full _

/-- A proposition of the rank `0` holds at every knowledge, so the claim that its native code is
true is known, and so is the stored update of that claim. -/
example (R : IProp Ordinal.{0} Unit GF) [HasRank R 0] :
    R ⊢ (Code.storedUpdate full full (truthCode (Code.native (L := L) R HasRank.fits))).pred
      (theory L).known :=
  (truth_intro (theory L) fun _ _ => .rfl).trans ((theory L).storedUpdate_of_known full _)

end Formula.ThirdParty
end NoStepIndex

end
