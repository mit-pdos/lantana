import NoStepIndex.Model.Formula.Theory
import NoStepIndex.Model.Formula.Code
import NoStepIndex.Model.Formula.Masks

/-! # Stored masked updates: a library of claims

A library of claims over the formula layer; it reaches no language. A stored update is the claim of
a masked update between two mask codes, with a postcondition: the fragment `updates M`, whose
operation is the pair of codes (`UpdateOp`) and whose one child is the postcondition. The codes
are in the universe of the carrier, which holds the masks of a rank (`MaskAt`) when the ranks are in
the larger universe. Its judgment (`updatesValidity L masks`) reads the codes by the mask map
`masks`: a stored update is valid at a knowledge `G` when the masked update at the decoder at `G`
gives the reading of the postcondition at `G`. The judgment does not use its injection, and every
installation of it is supported (`updatesValidity_preservesFits`). Where it is installed
(`Updates T masks`), the code of a stored update (`Code.storedUpdate E₁ E₂ P`) means the
knowledge at its claim (`Claim.storedUpdate`); the code is known when the masked update holds at
every global knowledge (`Theory.storedUpdate_intro`), and a known one runs at what is known, by
consistency (`Theory.storedUpdate_elim`), and at every global knowledge
(`Theory.Generated.storedUpdate_le_valid`). A known key gives the known stored update of its code at
equal masks (`Theory.storedUpdate_of_known`). The claim at a global knowledge does not give the
masked update there (`Examples/Model/Formula/UpdateBoundary.lean`). See `docs/two-foundations.md`
§5.

## Main statements

`Theory.valid_storedUpdate`, `Theory.storedUpdate_intro`, `Theory.storedUpdate_elim`,
`Theory.storedUpdate_of_known`, `updatesValidity_preservesFits` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v x

/-! ## The fragment -/

/-- The masks of a stored update: the code of the mask it starts from and the code of the mask it
ends at. -/
structure UpdateOp (M : Type x) : Type x where
  /-- The code of the initial mask. -/
  initial : M
  /-- The code of the final mask. -/
  final : M

/-- The fragment of the stored updates over the mask codes `M`: an operation is the pair of mask
codes, with one child, the postcondition. -/
abbrev updates (M : Type x) : Fragment.{x} := ⟨UpdateOp M, fun _ _ => PUnit⟩

/-- The claim of the stored update from the mask code `E₁` to `E₂` of the postcondition `p`. -/
def Claim.storedUpdate {S A : Signature.{x}} {X M : Type x} [FragmentIn (updates M) A]
    (E₁ E₂ : M) (p : Form S A X) : Claim S A X :=
  Claim.inject (F := updates M) ⟨⟨E₁, E₂⟩, fun _ => p⟩

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {M : Type (max u v)}

open Formula.Notation

/-! ## The code -/

namespace Code
variable {L : Level S A B GF r} [FragmentIn (updates M) A]

/-- The code of the stored update from the mask code `E₁` to `E₂` of the postcondition `P`: the
ask of its claim. -/
abbrev storedUpdate (E₁ E₂ : M) (P : Code L) : Code L :=
  ask (F := updates M) ⟨E₁, E₂⟩ fun _ => P

end Code

/-! ## The judgment -/

variable [InvIn GF (Form S A)]

/-- The judgment of the stored updates at the level `L`, with the mask codes read by `masks`: a
stored update is valid at the knowledge `G` when the masked update at the decoder at `G`, from the
mask of its initial code to the mask of its final code, gives the reading of its postcondition at
`G`. The injection is not used. -/
def updatesValidity (L : Level S A B GF r) (masks : MaskMap r M) : Validity L (updates M) where
  valid _ G a := fupd L.domain (L.dec G) (masks.read a.op.initial) (masks.read a.op.final)
    (L.eval G (a.kids ⟨⟩))

/-- The judgment of the stored updates preserves fitting at `Rank.succ r`, with every injection:
the masked update of a reading that fits, between two masks below `Rank.succ r`, at a stratified
decoder. -/
theorem updatesValidity_preservesFits (L : Level S A B GF r) (masks : MaskMap r M)
    (ι : Local (updates M) → Cl) : (updatesValidity L masks).PreservesFits ι := fun _ hG _ =>
  haveI := L.stratified hG
  fits_fupd (masks.subset _) (masks.subset _) (L.fits_eval hG _)

/-- The stored updates, a fragment of the claim signature, are installed in the theory `T`, with
the mask codes read by `masks`, which the theory determines: the judgment at their slot is
`updatesValidity L masks`. -/
class Updates {L : Level S A B GF r} (T : Theory L) {M : outParam (Type (max u v))}
    (masks : outParam (MaskMap r M)) [FragmentIn (updates M) A] : Prop where
  /-- The judgment of the stored updates is installed in the theory. -/
  installed : ValidityIn T (updatesValidity L masks)

attribute [instance] Updates.installed

/-! ## The rules -/

section Rules
variable {L : Level S A B GF r} (T : Theory L) {masks : MaskMap r M}

/-- The masked update of `T` at the knowledge `G`: over the domain of the level, at the decoder at
`G`, from the mask that the mask map of the installed stored updates reads from the code `E₁` to
the mask it reads from `E₂`. -/
abbrev Theory.fupdAt [FragmentIn (updates M) A] [Updates T masks] (G : Know) (E₁ E₂ : M)
    (P : IProp I B GF) : IProp I B GF :=
  fupd L.domain (L.dec G) (masks.read E₁) (masks.read E₂) P

variable [FragmentIn (updates M) A] [Updates T masks]

/-- The dispatch law at the claim of a stored update: the masked update at the decoder at `G`
between the masks of its codes, of the reading of its postcondition at `G`. -/
theorem Theory.valid_storedUpdate (G : Know) (E₁ E₂ : M) (p : Fm) :
    T.valid G (Claim.storedUpdate E₁ E₂ p) = T.fupdAt G E₁ E₂ (L.eval G p) :=
  T.valid_inject (updatesValidity L masks) G _

/-- Introduction: a stored update is known when the masked update of its postcondition holds at
every global knowledge. -/
theorem Theory.storedUpdate_intro {R : IProp I B GF} {E₁ E₂ : M} {P : Code L}
    (h : ∀ G, T.Generated G → R ⊢ T.fupdAt G E₁ E₂ (P.pred G)) :
    R ⊢ (Code.storedUpdate E₁ E₂ P).pred T.known :=
  T.known_inject_intro (updatesValidity L masks) fun G hG => by
    show R ⊢ T.fupdAt G E₁ E₂ (L.eval G P.form)
    rw [P.read]
    exact h G hG

/-- Elimination: a known stored update runs at what is known, from its initial mask to its final
mask, with the meaning of its postcondition at what is known. -/
theorem Theory.storedUpdate_elim (E₁ E₂ : M) (P : Code L) :
    (Code.storedUpdate E₁ E₂ P).pred T.known ⊢ T.fupdAt T.known E₁ E₂ (P.pred T.known) := by
  rw [← P.read]
  exact T.known_inject_elim (updatesValidity L masks) _

include masks in
/-- A known key gives the known stored update of its code at equal masks. -/
theorem Theory.storedUpdate_of_known (E : M) (k : Cl) :
    T.known k ⊢ (Code.storedUpdate E E (Code.ofClaim (L := L) k)).pred T.known :=
  T.storedUpdate_intro fun _ hG => (hG.known_le k).trans fupd_intro

end Rules

/-- A known stored update runs at every global knowledge, as consequence proofs use it. -/
theorem Theory.Generated.storedUpdate_le_valid {L : Level S A B GF r} {T : Theory L}
    {masks : MaskMap r M} [FragmentIn (updates M) A] [Updates T masks] {G : Know}
    (hG : T.Generated G) (E₁ E₂ : M) (P : Code L) :
    (Code.storedUpdate E₁ E₂ P).pred T.known ⊢ T.fupdAt G E₁ E₂ (P.pred G) := by
  rw [← P.read]
  exact hG.known_inject_le_valid (updatesValidity L masks) _

end Formula
end NoStepIndex

end
