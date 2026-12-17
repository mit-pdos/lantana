module

public import NoStepIndex.Model.Formula.Theory
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.Model.Formula.Masks

/-! # Stored masked updates: a library of claims

A library of claims over the formula layer; it reaches no language. A stored update is the claim of
a masked update between two mask codes, with a postcondition: the fragment `updates M`, whose
operation is the pair of mask codes (`UpdateOp`) and whose one child is the postcondition
(`storedUpdateClaim`). The mask codes are in the universe of the carrier, which holds the masks of
a rank (`MaskAt`) when the ranks are in the larger universe. The local claim of a stored update
whose codes give the children (`Code.storedUpdateClaim E₁ E₂ p`) has a code that means the
knowledge at its claim (`Code.storedUpdate E₁ E₂ p`). The validity of the stored updates
(`updatesValidity L masks`) reads the mask codes by the mask map `masks`: a stored update is valid
at a knowledge `G` when the masked update at the decoder at `G` gives the reading of the
postcondition at `G`. It does not use its injection, and it preserves fitting at every injection
(`updatesValidity_preservesFits`). Where it is installed (`Updates T masks`), with the masked
update of the theory at a knowledge (`Theory.fupdAt`) and the dispatch law
(`Theory.valid_storedUpdate`), a stored update is known when its masked update holds at every
generated knowledge (`Theory.storedUpdate_intro`), and a known one runs at what is known, by
consistency (`Theory.storedUpdate_elim`); a known claim gives the known stored update of its code
at equal masks (`Theory.storedUpdate_of_known`); a known stored update runs at every generated
knowledge (`Theory.Generated.storedUpdate_le_valid`). The claim at a generated knowledge does not
give the masked update there (`Examples/Model/Formula/UpdateLimit.lean`). See
`docs/two-foundations.md` §5.

## Main statements

`Theory.valid_storedUpdate`, `Theory.storedUpdate_intro`, `Theory.storedUpdate_elim`,
`Theory.storedUpdate_of_known`, `updatesValidity_preservesFits` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v m

/-! ## The fragment -/

/-- The operation of a stored update: the mask code that it starts from and the mask code that it
ends at. -/
structure UpdateOp (M : Type m) : Type m where
  /-- The mask code of the initial mask. -/
  initial : M
  /-- The mask code of the final mask. -/
  final : M

/-- The fragment of the stored updates over the mask codes `M`: an operation is the pair of mask
codes, with one child, the postcondition. -/
abbrev updates (M : Type m) : Fragment.{m} := ⟨UpdateOp M, fun _ _ => PUnit⟩

/-- The local claim of the stored update from the mask code `E₁` to `E₂` of the postcondition
`x`. -/
abbrev storedUpdateClaim {M X Y : Type m} (E₁ E₂ : M) (x : Y) : Args (updates M) X Y :=
  ⟨⟨E₁, E₂⟩, fun _ => x⟩

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {M : Type (max u v)}

open Formula.Notation

/-! ## The code -/

namespace Code
variable {L : Level S A B GF r}

/-- The local claim of the stored update from `E₁` to `E₂` whose postcondition is the code `p`:
the claim keeps the formula, the code its meaning. -/
abbrev storedUpdateClaim (E₁ E₂ : M) (p : Code L) : Local (updates M) :=
  Formula.storedUpdateClaim E₁ E₂ p.form

variable [FragmentIn (updates M) A]

/-- The code of the stored update from the mask code `E₁` to `E₂` of the postcondition `p`: the
ask of its claim. -/
abbrev storedUpdate (E₁ E₂ : M) (p : Code L) : Code L :=
  ofClaim (Claim.inject (storedUpdateClaim E₁ E₂ p))

end Code

/-! ## The validity -/

variable [InvIn GF (Form S A)]

/-- The validity of the stored updates at the level `L`, with the mask codes read by `masks`: a
stored update is valid at the knowledge `G` when the masked update at the decoder at `G`, from the
mask of its initial mask code to the mask of its final mask code, gives the reading of its
postcondition at `G`. The injection is not used. -/
def updatesValidity (L : Level S A B GF r) (masks : MaskMap r M) : Validity L (updates M) where
  valid _ G a := fupd L.domain (L.dec G) (masks.read a.op.initial) (masks.read a.op.final)
    (L.eval G (a.kids ⟨⟩))

/-- The validity of the stored updates preserves fitting at `Rank.succ r`, with every injection:
the masked update of a reading that fits, between two masks below `Rank.succ r`, at a stratified
decoder. -/
theorem updatesValidity_preservesFits (L : Level S A B GF r) (masks : MaskMap r M)
    (ι : Local (updates M) → Cl) : (updatesValidity L masks).PreservesFits ι := fun _ hG _ =>
  haveI := L.stratified hG
  fits_fupd (masks.subset _) (masks.subset _) (L.fits_eval hG _)

/-- The stored updates, a fragment of the ask signature, are installed in the theory `T`, with
the mask codes read by `masks`, which the theory determines: the validity at their slot is
`updatesValidity L masks`. -/
class Updates {L : Level S A B GF r} (T : Theory L) {M : outParam (Type (max u v))}
    (masks : outParam (MaskMap r M)) [FragmentIn (updates M) A] : Prop where
  /-- The validity of the stored updates is installed in the theory. -/
  installed : ValidityIn T (updatesValidity L masks)

attribute [instance] Updates.installed

/-! ## The rules -/

section Rules
variable {L : Level S A B GF r} (T : Theory L) {masks : MaskMap r M}

/-- The masked update of `T` at the knowledge `G`: over the domain of the level, at the decoder at
`G`, from the mask that the mask map of the installed stored updates reads from the mask code `E₁`
to the mask that it reads from `E₂`. -/
abbrev Theory.fupdAt [FragmentIn (updates M) A] [Updates T masks] (G : Know) (E₁ E₂ : M)
    (P : IProp I B GF) : IProp I B GF :=
  fupd L.domain (L.dec G) (masks.read E₁) (masks.read E₂) P

variable [FragmentIn (updates M) A] [Updates T masks]

/-- The dispatch law at the claim of a stored update: the masked update at the decoder at `G`
between the masks of its mask codes, of the reading of its postcondition at `G`. -/
theorem Theory.valid_storedUpdate (G : Know) (E₁ E₂ : M) (x : Fm) :
    T.valid G (Claim.inject (storedUpdateClaim E₁ E₂ x)) = T.fupdAt G E₁ E₂ (L.eval G x) :=
  T.valid_inject (updatesValidity L masks) G _

/-- Introduction: a stored update is known when the masked update of its postcondition holds at
every generated knowledge. -/
theorem Theory.storedUpdate_intro {P : IProp I B GF} {E₁ E₂ : M} {p : Code L}
    (h : ∀ G, T.Generated G → P ⊢ T.fupdAt G E₁ E₂ (p.pred G)) :
    P ⊢ T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) :=
  T.known_inject_intro (updatesValidity L masks) fun G hG => by
    change P ⊢ T.fupdAt G E₁ E₂ (L.eval G p.form)
    rw [p.read]
    exact h G hG

/-- Elimination: a known stored update runs at what is known, from its initial mask to its final
mask, with the meaning of its postcondition at what is known. -/
theorem Theory.storedUpdate_elim (E₁ E₂ : M) (p : Code L) :
    T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢
      T.fupdAt T.known E₁ E₂ (p.pred T.known) := by
  rw [← p.read]
  exact T.known_inject_elim (updatesValidity L masks) _

include masks in
/-- A known claim gives the known stored update of its code at equal masks. -/
theorem Theory.storedUpdate_of_known (E : M) (c : Cl) :
    T.known c ⊢ T.known (Claim.inject (Code.storedUpdateClaim E E (Code.ofClaim (L := L) c))) :=
  T.storedUpdate_intro fun _ hG => (hG.known_le c).trans fupd_intro

end Rules

/-- A known stored update runs at every generated knowledge, as consequence proofs use it. -/
theorem Theory.Generated.storedUpdate_le_valid {L : Level S A B GF r} {T : Theory L}
    {masks : MaskMap r M} [FragmentIn (updates M) A] [Updates T masks] {G : Know}
    (hG : T.Generated G) (E₁ E₂ : M) (p : Code L) :
    T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢ T.fupdAt G E₁ E₂ (p.pred G) := by
  rw [← p.read]
  exact hG.known_inject_le_valid (updatesValidity L masks) _

end Formula
end NoStepIndex

end
