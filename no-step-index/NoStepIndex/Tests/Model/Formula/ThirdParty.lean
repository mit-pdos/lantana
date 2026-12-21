module

public import NoStepIndex.Tests.Model.Formula.UpdateWorld
public import NoStepIndex.Tests.Model.Formula.TruthLibrary

/-! # A third party's library beside the stored updates

The library of `TruthLibrary.lean` installed beside the stored updates: a lemma over every theory
with the stored updates (`storedUpdate_seq`) holds here and at the world of `UpdateWorld.lean`,
and the claims of the two libraries nest both ways. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Formula.ThirdParty
open NoStepIndex.Formula
open Iris Iris.BI ORA
open Ordinals
open Formula.TruthLibrary

/-! ## A lemma over every theory with the stored updates -/

section Seq
variable {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  [InvIn GF (Form S A)] {r : Ordinal.{0}} {L : Level S A B GF r}

theorem storedUpdate_seq (T : Theory L) [FragmentIn updates A] [Updates T]
    (E₁ E₂ E₃ : NSet Name) (p : Code L) :
    (Code.storedUpdate E₁ E₂ (Code.storedUpdate E₂ E₃ p)).pred T.known ⊢
      L.fupdAt T.known E₁ E₃ (p.pred T.known) :=
  (T.storedUpdate_elim E₁ E₂ _).trans (fupd_elim (T.storedUpdate_elim E₂ E₃ p))

end Seq

/-! ## At the world of the stored updates alone -/

section Alone
open UpdateWorld
variable {L : Level nodes asks Ghost.OneShot UpdateWorld.GF (0 : Ordinal.{0})} [Handles L]
  {N : NSet Name}

example :
    (Code.storedUpdate ⊤ ⊤ (allocCell (L := L) N)).pred (theory L).known ⊢
      L.fupdAt (theory L).known ⊤ ⊤ ((cell (L := L)).handle N) :=
  storedUpdate_seq (theory L) ⊤ ⊤ ⊤ _

end Alone

/-! ## A world with two slots of the asks -/

/-- The slots of the asks. -/
inductive AskSlot where
  /-- The stored updates. -/
  | update
  /-- The claims that a formula is true. -/
  | truth

/-- The fragment at each slot of the asks. -/
def askParts : AskSlot → Fragment.{1}
  | .update => updates
  | .truth => truth

/-- The ask signature. -/
abbrev asks : Signature.{1} := ⟨AskSlot, askParts⟩

/-- The node signature: no node. -/
abbrev nodes : Signature.{1} := ⟨Empty, nofun⟩

/-- The ghost state of the invariants whose labels are the formulas over `nodes` and `asks`. -/
abbrev GF : Type 1 → Type 1 := Over (Form nodes asks) RegF

instance : FragmentIn updates asks := ⟨.update, rfl⟩

instance : FragmentIn truth asks := ⟨.truth, rfl⟩

variable (L : Level nodes asks Unit GF (0 : Ordinal.{0}))

/-- The validity at each slot of the asks. -/
def validity : (i : AskSlot) → Validity L (asks.part i)
  | .update => updatesValidity L
  | .truth => truthValidity L

/-- The theory of the two libraries. -/
def theory : Theory L := ⟨validity L⟩

instance : Updates (theory L) := ⟨rfl⟩

instance : Truth (theory L) := ⟨rfl⟩

instance : (theory L).PreservesFits where
  validity_preservesFits
    | .update => updatesValidity_preservesFits L _
    | .truth => truthValidity_preservesFits L _

variable {L}

/-- Rank inference sees through the decoder at what is known. -/
example : DecBelow (L.dec (theory L).known) (Rank.succ 0) := inferInstance

/-- `storedUpdate_seq` at this world, on the claim that `p` is true. -/
example (p : Code L) :
    (Code.storedUpdate ⊤ ⊤ (Code.storedUpdate ⊤ ⊤ (truthCode p))).pred (theory L).known ⊢
      L.fupdAt (theory L).known ⊤ ⊤ (p.pred (theory L).known) :=
  (storedUpdate_seq (theory L) ⊤ ⊤ ⊤ _).trans (fupd_mono (truth_elim _ p))

/-- The claims nest the other way: the claim that a stored update is true. -/
example (E₁ E₂ : NSet Name) (p : Code L) :
    (truthCode (Code.storedUpdate E₁ E₂ p)).pred (theory L).known ⊢
      L.fupdAt (theory L).known E₁ E₂ (p.pred (theory L).known) :=
  (truth_elim _ _).trans ((theory L).storedUpdate_elim E₁ E₂ p)

/-- A known claim of the other library gives the known stored update of its code at equal masks. -/
example (p : Code L) :
    (truthCode p).pred (theory L).known ⊢
      (Code.storedUpdate ⊤ ⊤ (truthCode p)).pred (theory L).known :=
  (theory L).storedUpdate_of_known ⊤ _

/-- A proposition of rank `0` gives the known claim that its native code is true. -/
example (R : IProp Ordinal.{0} Unit GF) [HasRank R 0] :
    R ⊢ (Code.storedUpdate ⊤ ⊤
      (truthCode (Code.native (L := L) R HasRank.fits))).pred (theory L).known :=
  (truth_intro (theory L) fun _ _ => .rfl).trans ((theory L).storedUpdate_of_known ⊤ _)

end Tests.Model.Formula.ThirdParty
end NoStepIndex

end
