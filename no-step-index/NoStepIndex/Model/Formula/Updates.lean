module

public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code

/-! # Stored masked updates: a library of claims

A stored update is the claim of a masked update between two masks with a postcondition (the
fragment `updates`), valid at a knowledge when the masked update of the level at it gives the
postcondition. Where the stored updates are installed (`Updates`), a known stored update runs at
what is known. See `docs/two-foundations.md` §5.

## Main statements
`Theory.storedUpdate_intro`, `Theory.storedUpdate_elim` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI

universe u v x

/-! ## The fragment -/

/-- The operation of a stored update: the mask that it starts from and the mask that it ends at.
It is a type of every universe, so that the fragment is in a signature of every universe. -/
structure UpdateOp : Type x where
  /-- The initial mask. -/
  initial : NSet Name
  /-- The final mask. -/
  final : NSet Name

/-- The fragment of the stored updates: the pair of masks, with one child, the postcondition. -/
abbrev updates : Fragment.{x} := ⟨UpdateOp.{x}, fun _ _ => PUnit⟩

/-- The local claim of the stored update from the mask `E₁` to `E₂` of the postcondition `y`. -/
abbrev storedUpdateClaim {X Y : Type x} (E₁ E₂ : NSet Name) (y : Y) : Args updates X Y :=
  ⟨⟨E₁, E₂⟩, fun _ => y⟩

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

/-! ## The code -/

namespace Code
variable {L : Level S A B GF r}

/-- The local claim of a stored update whose postcondition is the code `p`, by its formula. -/
abbrev storedUpdateClaim (E₁ E₂ : NSet Name) (p : Code L) : L.Local updates :=
  Formula.storedUpdateClaim E₁ E₂ p.form

variable [FragmentIn updates.{max u v} A]

/-- The code of the stored update from `E₁` to `E₂` of `p`: the ask of its claim. -/
abbrev storedUpdate (E₁ E₂ : NSet Name) (p : Code L) : Code L :=
  ofClaim (Claim.inject (storedUpdateClaim E₁ E₂ p))

end Code

/-! ## The validity -/

variable [InvIn GF (Form S A)]

/-- The validity of the stored updates: a stored update is valid at the knowledge `G` when the
masked update of the level at `G` between its masks gives the reading of its postcondition. -/
def updatesValidity (L : Level S A B GF r) : Validity L updates where
  valid _ G a := L.fupdAt G a.op.initial a.op.final (L.eval G (a.kids ⟨⟩))

theorem updatesValidity_preservesFits (L : Level S A B GF r) (ι : L.Local updates → L.Claim) :
    (updatesValidity L).PreservesFits ι := fun _ hG _ =>
  haveI := L.stratified hG
  fits_fupd (Std.lt_of_le_of_lt (Rank.zero_le r) (Rank.lt_succ r)) (L.fits_eval hG _)

instance updatesValidity_preservesFitsAll (L : Level S A B GF r) :
    (updatesValidity L).PreservesFitsAll :=
  ⟨updatesValidity_preservesFits L⟩

instance updates_validityFor (L : Level S A B GF r) : ValidityFor updates L (updatesValidity L) :=
  ⟨⟩

/-- The stored updates are installed in the theory `T`. A reducible name of the membership of the
validity, so that instance search finds the installation where it finds the membership. -/
abbrev Updates {L : Level S A B GF r} (T : Theory L) [FragmentIn updates.{max u v} A] : Prop :=
  ValidityIn T (updatesValidity L)

/-! ## The rules -/

section Rules
variable {L : Level S A B GF r} (T : Theory L) [FragmentIn updates.{max u v} A] [Updates T]

theorem Theory.valid_storedUpdate (G : L.Know) (E₁ E₂ : NSet Name) (x : L.Fm) :
    T.valid G (Claim.inject (storedUpdateClaim E₁ E₂ x)) = L.fupdAt G E₁ E₂ (L.eval G x) :=
  T.valid_inject (updatesValidity L) G _

theorem Theory.storedUpdate_intro {P : IProp I B GF} {E₁ E₂ : NSet Name} {p : Code L}
    (h : ∀ G, T.Generated G → P ⊢ L.fupdAt G E₁ E₂ (p.pred G)) :
    P ⊢ T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) :=
  T.known_inject_intro (updatesValidity L) fun G hG => by
    change P ⊢ L.fupdAt G E₁ E₂ (L.eval G p.form)
    rw [p.read]
    exact h G hG

theorem Theory.storedUpdate_elim (E₁ E₂ : NSet Name) (p : Code L) :
    T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢
      L.fupdAt T.known E₁ E₂ (p.pred T.known) := by
  rw [← p.read]
  exact T.known_inject_elim (updatesValidity L) _

theorem Theory.storedUpdate_of_known (E : NSet Name) (c : L.Claim) :
    T.known c ⊢ T.known (Claim.inject (Code.storedUpdateClaim E E (Code.ofClaim (L := L) c))) :=
  T.storedUpdate_intro fun _ hG => (hG.known_le c).trans fupd_intro

end Rules

theorem Theory.Generated.storedUpdate_le_valid {L : Level S A B GF r} {T : Theory L}
    [FragmentIn updates.{max u v} A] [Updates T] {G : L.Know} (hG : T.Generated G)
    (E₁ E₂ : NSet Name) (p : Code L) :
    T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢ L.fupdAt G E₁ E₂ (p.pred G) := by
  rw [← p.read]
  exact hG.known_inject_le_valid (updatesValidity L) _

end Formula
end NoStepIndex

end
