module

public import NoStepIndex.ProgramLogic.IProp
public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code

/-! # Stored masked updates: a library of claims

A library of claims over the formula layer, which reaches no language and on which no theorem of
the core rests. A stored update is the claim of a masked update between two masks, sets of names,
with a postcondition (the fragment `updates`). It is valid at a knowledge when that masked update,
under the bound of the level and at the decoder of the knowledge, gives the postcondition
(`updatesValidity`), which preserves fitting with every injection. The library declares its
validity (`updates_validityFor`), and the stored updates are installed wherever their validity is
(`Updates.of_validityIn`), so a theory of a sum of ask signatures with that validity at one part
installs them with no line (`Model/Formula/Sum.lean`). Where they are installed, a known stored
update runs at what is known (`Theory.storedUpdate_elim`), and the claim of a generated knowledge
need not run there (`Examples/Model/Formula/UpdateLimit.lean`). See `docs/two-foundations.md` §5.
-/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Ordinals (Ordinal)

/-! ## The fragment -/

/-- The operation of a stored update: the mask that it starts from and the mask that it ends at.
It is in `Type 1`, so that the fragment is in the signatures of the program logic, which are in
the universe of the propositions. -/
structure UpdateOp : Type 1 where
  /-- The initial mask. -/
  initial : NSet Name
  /-- The final mask. -/
  final : NSet Name

/-- The fragment of the stored updates: an operation is the pair of masks, with one child, the
postcondition. -/
abbrev updates : Fragment.{1} := ⟨UpdateOp, fun _ _ => PUnit⟩

/-- The local claim of the stored update from the mask `E₁` to `E₂` of the postcondition `x`. -/
abbrev storedUpdateClaim {X Y : Type 1} (E₁ E₂ : NSet Name) (x : Y) : Args updates X Y :=
  ⟨⟨E₁, E₂⟩, fun _ => x⟩

variable {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {r : Ordinal.{0}}

open Formula.Notation

/-! ## The code -/

namespace Code
variable {L : Level S A B GF r}

/-- The local claim of the stored update from `E₁` to `E₂` whose postcondition is the code `p`:
the claim keeps the formula, the code its meaning. -/
abbrev storedUpdateClaim (E₁ E₂ : NSet Name) (p : Code L) : Local updates :=
  Formula.storedUpdateClaim E₁ E₂ p.form

variable [FragmentIn updates A]

/-- The code of the stored update from the mask `E₁` to `E₂` of the postcondition `p`: the ask of
its claim. -/
abbrev storedUpdate (E₁ E₂ : NSet Name) (p : Code L) : Code L :=
  ofClaim (Claim.inject (storedUpdateClaim E₁ E₂ p))

end Code

/-! ## The validity -/

variable [InvIn GF (Form S A)]

/-- The validity of the stored updates at the level `L`: a stored update is valid at the knowledge
`G` when the masked update under the bound of the level, at the decoder at `G`, from its initial
mask to its final mask, gives the reading of its postcondition at `G`. The injection is not used.
-/
def updatesValidity (L : Level S A B GF r) : Validity L updates where
  valid _ G a := fupd L.bound (L.dec G) a.op.initial a.op.final (L.eval G (a.kids ⟨⟩))

/-- The validity of the stored updates preserves fitting at `Rank.succ r`, with every injection:
the masked update of a reading that fits, under the bound `.rank (Rank.succ r)`, at a stratified
decoder, at every mask. -/
theorem updatesValidity_preservesFits (L : Level S A B GF r) (ι : Local updates → Cl) :
    (updatesValidity L).PreservesFits ι := fun _ hG _ =>
  haveI := L.stratified hG
  fits_fupd (Std.lt_of_le_of_lt (Rank.zero_le r) (Rank.lt_succ r)) (L.fits_eval hG _)

/-- The stored updates, a fragment of the ask signature, are installed in the theory `T`: the
validity at their slot is `updatesValidity L`. -/
class Updates {L : Level S A B GF r} (T : Theory L) [FragmentIn updates A] : Prop where
  /-- The validity of the stored updates is installed in the theory. -/
  installed : ValidityIn T (updatesValidity L)

attribute [instance] Updates.installed

/-- The validity of the stored updates preserves fitting with every injection: the fitting of the
validities of a sum of ask signatures with the stored updates at one part is found from it. -/
instance updatesValidity_preservesFitsAll (L : Level S A B GF r) :
    (updatesValidity L).PreservesFitsAll :=
  ⟨updatesValidity_preservesFits L⟩

/-- The library of the stored updates declares their validity, at every level. -/
instance updates_validityFor (L : Level S A B GF r) : ValidityFor updates L (updatesValidity L) :=
  ⟨⟩

/-- The stored updates are installed where their validity is: instance search finds them in the
theory of a family of validities (`Validities.theory_validityIn`). -/
instance Updates.of_validityIn [FragmentIn updates A] {L : Level S A B GF r} {T : Theory L}
    [ValidityIn T (updatesValidity L)] : Updates T :=
  ⟨inferInstance⟩

/-! ## The rules -/

section Rules
variable {L : Level S A B GF r} (T : Theory L) [FragmentIn updates A] [Updates T]

/-- The dispatch law at the claim of a stored update: the masked update at the decoder at `G`
between its masks, of the reading of its postcondition at `G`. -/
theorem Theory.valid_storedUpdate (G : Cl → iProp B GF) (E₁ E₂ : NSet Name) (x : Fm) :
    T.valid G (Claim.inject (storedUpdateClaim E₁ E₂ x)) = T.fupdAt G E₁ E₂ (L.eval G x) :=
  T.valid_inject (updatesValidity L) G _

/-- Introduction: a stored update is known when the masked update of its postcondition holds at
every generated knowledge. -/
theorem Theory.storedUpdate_intro {P : iProp B GF} {E₁ E₂ : NSet Name} {p : Code L}
    (h : ∀ G, T.Generated G → P ⊢ T.fupdAt G E₁ E₂ (p.pred G)) :
    P ⊢ T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) :=
  T.known_inject_intro (updatesValidity L) fun G hG => by
    change P ⊢ T.fupdAt G E₁ E₂ (L.eval G p.form)
    rw [p.read]
    exact h G hG

/-- Elimination: a known stored update runs at what is known, from its initial mask to its final
mask, with the meaning of its postcondition at what is known. -/
theorem Theory.storedUpdate_elim (E₁ E₂ : NSet Name) (p : Code L) :
    T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢
      T.fupdAt T.known E₁ E₂ (p.pred T.known) := by
  rw [← p.read]
  exact T.known_inject_elim (updatesValidity L) _

/-- A known claim gives the known stored update of its code at equal masks. -/
theorem Theory.storedUpdate_of_known (E : NSet Name) (c : Cl) :
    T.known c ⊢ T.known (Claim.inject (Code.storedUpdateClaim E E (Code.ofClaim (L := L) c))) :=
  T.storedUpdate_intro fun _ hG => (hG.known_le c).trans fupd_intro

end Rules

/-- A known stored update runs at every generated knowledge, as consequence proofs use it. -/
theorem Theory.Generated.storedUpdate_le_valid {L : Level S A B GF r} {T : Theory L}
    [FragmentIn updates A] [Updates T] {G : Cl → iProp B GF} (hG : T.Generated G)
    (E₁ E₂ : NSet Name) (p : Code L) :
    T.known (Claim.inject (Code.storedUpdateClaim E₁ E₂ p)) ⊢ T.fupdAt G E₁ E₂ (p.pred G) := by
  rw [← p.read]
  exact hG.known_inject_le_valid (updatesValidity L) _

end Formula
end NoStepIndex

end
