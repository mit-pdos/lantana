module

public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code

/-! # Stored masked updates: a library of claims

A library of claims over the formula layer, beside the connectives and the handles, which reaches
no language and on which no theorem of the core rests. A stored update is the claim of a masked
update between two masks, sets of names, with a postcondition (the fragment `updates`). It is
valid at a knowledge when the masked update of the level at that knowledge (`Level.fupdAt`) gives
the postcondition (`updatesValidity`), which preserves fitting with every injection. The library
declares its validity (`updates_validityFor`, an instance of `ValidityFor`,
`Model/Formula/Sum.lean`), and the installation of the stored updates is the membership of their
validity (`Updates`, a reducible name), so a theory of a sum of ask signatures with that validity
at one part installs them with no line. Where they are installed, a known stored update runs at
what is known (`Theory.storedUpdate_elim`), and the claim of a generated knowledge need not run
there (`Examples/Model/Formula/UpdateLimit.lean`). See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v x

/-! ## The fragment -/

/-- The operation of a stored update: the mask that it starts from and the mask that it ends at.
It is a type of every universe, so that the fragment is in a signature of every universe. -/
structure UpdateOp : Type x where
  /-- The initial mask. -/
  initial : NSet Name
  /-- The final mask. -/
  final : NSet Name

/-- The fragment of the stored updates: an operation is the pair of masks, with one child, the
postcondition. -/
abbrev updates : Fragment.{x} := ⟨UpdateOp.{x}, fun _ _ => PUnit⟩

/-- The local claim of the stored update from the mask `E₁` to `E₂` of the postcondition `y`. -/
abbrev storedUpdateClaim {X Y : Type x} (E₁ E₂ : NSet Name) (y : Y) : Args updates X Y :=
  ⟨⟨E₁, E₂⟩, fun _ => y⟩

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

/-! ## The code -/

namespace Code
variable {L : Level S A B GF r}

/-- The local claim of the stored update from `E₁` to `E₂` whose postcondition is the code `p`:
the claim keeps the formula, the code its meaning. -/
abbrev storedUpdateClaim (E₁ E₂ : NSet Name) (p : Code L) : L.Local updates :=
  Formula.storedUpdateClaim E₁ E₂ p.form

variable [FragmentIn updates.{max u v} A]

/-- The code of the stored update from the mask `E₁` to `E₂` of the postcondition `p`: the ask of
its claim. -/
abbrev storedUpdate (E₁ E₂ : NSet Name) (p : Code L) : Code L :=
  ofClaim (Claim.inject (storedUpdateClaim E₁ E₂ p))

end Code

/-! ## The validity -/

variable [InvIn GF (Form S A)]

/-- The validity of the stored updates at the level `L`: a stored update is valid at the knowledge
`G` when the masked update of the level at `G`, from its initial mask to its final mask, gives the
reading of its postcondition at `G`. The injection is not used. -/
def updatesValidity (L : Level S A B GF r) : Validity L updates where
  valid _ G a := L.fupdAt G a.op.initial a.op.final (L.eval G (a.kids ⟨⟩))

/-- The validity of the stored updates preserves fitting at `Rank.succ r`, with every injection:
the masked update of a reading that fits, under the bound `.rank (Rank.succ r)`, at a stratified
decoder, at every mask. -/
theorem updatesValidity_preservesFits (L : Level S A B GF r) (ι : L.Local updates → L.Claim) :
    (updatesValidity L).PreservesFits ι := fun _ hG _ =>
  haveI := L.stratified hG
  fits_fupd (Std.lt_of_le_of_lt (Rank.zero_le r) (Rank.lt_succ r)) (L.fits_eval hG _)

/-- The validity of the stored updates preserves fitting with every injection: the fitting of the
validities of a sum of ask signatures with the stored updates at one part is found from it. -/
instance updatesValidity_preservesFitsAll (L : Level S A B GF r) :
    (updatesValidity L).PreservesFitsAll :=
  ⟨updatesValidity_preservesFits L⟩

/-- The library of the stored updates declares their validity, at every level. -/
instance updates_validityFor (L : Level S A B GF r) : ValidityFor updates L (updatesValidity L) :=
  ⟨⟩

/-- The stored updates, a fragment of the ask signature, are installed in the theory `T`: the
validity at their slot is `updatesValidity L`. A reducible name of the membership of the validity,
so that instance search finds the installation where it finds the membership, in the theory of a
family of validities by `Validities.theory_validityIn`. -/
abbrev Updates {L : Level S A B GF r} (T : Theory L) [FragmentIn updates.{max u v} A] : Prop :=
  ValidityIn T (updatesValidity L)

/-! ## The rules -/

section Rules
variable {L : Level S A B GF r} (T : Theory L) [FragmentIn updates.{max u v} A] [Updates T]

/-- The dispatch law at the claim of a stored update: the masked update at `G` between its masks,
of the reading of its postcondition at `G`. -/
theorem Theory.valid_storedUpdate (G : L.Know) (E₁ E₂ : NSet Name) (x : L.Fm) :
    T.valid G (Claim.inject (storedUpdateClaim E₁ E₂ x)) = L.fupdAt G E₁ E₂ (L.eval G x) :=
  T.valid_inject (updatesValidity L) G _

/-- Introduction: a stored update is known when the masked update of its postcondition holds at
every generated knowledge. -/
theorem Theory.storedUpdate_intro {P : IProp I B GF} {E₁ E₂ : NSet Name} {p : Code L}
    (h : ∀ G, T.Generated G → P ⊢ L.fupdAt G E₁ E₂ (p.pred G)) :
    P ⊢ T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) :=
  T.known_inject_intro (updatesValidity L) fun G hG => by
    change P ⊢ L.fupdAt G E₁ E₂ (L.eval G p.form)
    rw [p.read]
    exact h G hG

/-- Elimination: a known stored update runs at what is known, from its initial mask to its final
mask, with the meaning of its postcondition at what is known. -/
theorem Theory.storedUpdate_elim (E₁ E₂ : NSet Name) (p : Code L) :
    T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢
      L.fupdAt T.known E₁ E₂ (p.pred T.known) := by
  rw [← p.read]
  exact T.known_inject_elim (updatesValidity L) _

/-- A known claim gives the known stored update of its code at equal masks. -/
theorem Theory.storedUpdate_of_known (E : NSet Name) (c : L.Claim) :
    T.known c ⊢ T.known (Claim.inject (Code.storedUpdateClaim E E (Code.ofClaim (L := L) c))) :=
  T.storedUpdate_intro fun _ hG => (hG.known_le c).trans fupd_intro

end Rules

/-- A known stored update runs at every generated knowledge, as consequence proofs use it. -/
theorem Theory.Generated.storedUpdate_le_valid {L : Level S A B GF r} {T : Theory L}
    [FragmentIn updates.{max u v} A] [Updates T] {G : L.Know} (hG : T.Generated G)
    (E₁ E₂ : NSet Name) (p : Code L) :
    T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢ L.fupdAt G E₁ E₂ (p.pred G) := by
  rw [← p.read]
  exact hG.known_inject_le_valid (updatesValidity L) _

end Formula
end NoStepIndex

end
