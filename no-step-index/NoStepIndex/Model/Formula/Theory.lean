module

public import NoStepIndex.Model.Formula.Syntax
public import NoStepIndex.Model.Knowledge.BIKnowledge

/-! # Validities, theories and what is known

A validity of a fragment (`Validity`) is the validity of its local claims at a knowledge, given
their injection into the claims. A theory (`Theory`) has a validity at each slot of `A`; a claim
is valid by the validity of its slot (`Theory.valid`), and what is known (`Theory.known`) is the
knowledge of `Model/Knowledge/Knowledge.lean` for that validity, the meet of the knowledges that
it generates (`Theory.Generated`), one for all the validities of the theory. A
library states its validity once and uses it wherever it is installed (`ValidityIn`,
`Theory.valid_inject`). What is known is consistent (`Theory.known_consistent`) and is introduced,
also by coinduction along a map into the claims and in a mixed position; the local rules at the
claims of an installed validity follow: introduction, coinduction and use at what is known
(`Theory.known_inject_cofix_map`, `Theory.known_inject_elim`). Preserving fitting is a separate
property (`Validity.PreservesFits`, `Theory.PreservesFits`): when every validity of a theory
preserves fitting at `Rank.succ r`, what is known fits there (`Theory.fits_known`), and the
interpretation at what is known is stratified. The masked update of a theory at a knowledge is
under the bound of its level, at the decoder at that knowledge (`Theory.fupdAt`): the word in
which the libraries of claims state their rules. See `docs/two-foundations.md` §5.

## Main statements

`Theory.valid_inject`, `Theory.known_consistent`, `Theory.fits_known` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-! ## Validities and theories -/

/-- A validity of the fragment `F` at the level `L`: the validity of a local claim at a knowledge,
given the injection of the local claims into the claims. -/
structure Validity (L : Level S A B GF r) (F : Fragment.{max u v}) where
  /-- The validity of the local claim `a` at the knowledge `G`, with the injection `ι`. -/
  valid : (Local F → Cl) → Know → Local F → IProp I B GF

/-- A theory at the level `L`: a validity of the fragment at each slot of `A`. -/
structure Theory (L : Level S A B GF r) where
  /-- The validity at each slot. -/
  validity : (i : A.Slot) → Validity L (A.part i)

variable {L : Level S A B GF r} {F : Fragment.{max u v}}

/-- The validity of a theory: a claim is valid by the validity of its slot, which sees the
injection of that slot. -/
def Theory.valid (T : Theory L) (G : Know) (c : Cl) : IProp I B GF :=
  (T.validity c.1).valid (fun a => ⟨c.1, a⟩) G c.2

/-- The knowledges that the validity of the theory generates. -/
abbrev Theory.Generated (T : Theory L) (G : Know) : Prop :=
  Lattice.Generated T.valid G

/-- What is known in the theory: the meet of the knowledges that its validity generates. -/
def Theory.known (T : Theory L) : Know :=
  Lattice.known T.valid

/-- The validity `V` of the fragment `F` is installed in the theory `T`: it is the validity of
the theory at the slot of `F`. -/
class ValidityIn (T : Theory L) [h : FragmentIn F A] (V : Validity L F) : Prop where
  /-- The validity at the slot of the fragment is `V`. -/
  agrees : cast (congrArg (Validity L) h.eq_part) V = T.validity h.slot

/-- The local dispatch law: the validity at the claim of a local claim is that of the validity
installed for its fragment, with the injection of the fragment. -/
theorem Theory.valid_inject (T : Theory L) [h : FragmentIn F A] (V : Validity L F)
    [hV : ValidityIn T V] (G : Know) (a : Local F) :
    T.valid G (Claim.inject a) = V.valid Claim.inject G a := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨heq⟩ := hV
  simp only [cast_eq] at heq
  subst heq
  rfl

/-! ## The rules of what is known -/

section Rules
variable (T : Theory L)

/-- What is known is a generated knowledge. -/
theorem Theory.generated_known : T.Generated T.known :=
  Lattice.generated_known

/-- The knowledge where every claim is `True` is generated: a generated knowledge need not be
consistent. -/
theorem Theory.generated_true : T.Generated fun _ => iprop(True) :=
  Lattice.generated_true

/-- What is known carries into every generated knowledge. -/
theorem Theory.Generated.known_le {T : Theory L} {G : Know} (hG : T.Generated G) (c : Cl) :
    T.known c ⊢ G c :=
  Lattice.Generated.known_le hG c

/-- What is known is valid at every generated knowledge. -/
theorem Theory.Generated.known_le_valid {T : Theory L} {G : Know} (hG : T.Generated G) (c : Cl) :
    T.known c ⊢ T.valid G c :=
  Lattice.Generated.known_le_apply hG c

/-- What is known is valid at what is known. -/
theorem Theory.known_consistent (c : Cl) : T.known c ⊢ T.valid T.known c :=
  T.generated_known.known_le_valid c

/-- Coinduction along a map into the claims, which may select different slots at different
indices. -/
theorem Theory.known_cofix_map {α : Type _} (ι : α → Cl) {P : α → IProp I B GF}
    (h : ∀ G, T.Generated G → (∀ i, P i ⊢ G (ι i)) → ∀ i, P i ⊢ T.valid G (ι i)) (i : α) :
    P i ⊢ T.known (ι i) :=
  NoStepIndex.Lattice.known_cofix_map ι h i

/-- Introduction: what is valid at every generated knowledge is known. -/
theorem Theory.known_intro {P : IProp I B GF} {c : Cl} (h : ∀ G, T.Generated G → P ⊢ T.valid G c) :
    P ⊢ T.known c :=
  NoStepIndex.Lattice.known_intro h

/-- Introduction with the recursive hypothesis: the claim at the generated knowledge may be
assumed. -/
theorem Theory.known_cofix {P : IProp I B GF} {c : Cl}
    (h : ∀ G, T.Generated G → (P ⊢ G c) → P ⊢ T.valid G c) : P ⊢ T.known c :=
  NoStepIndex.Lattice.known_cofix h

/-- Introduction in a mixed position: `P ⊢ T.known c -∗ T.known c'` if at every generated
knowledge `G`, `P` with `G c` gives the validity of `c'` at `G`. -/
theorem Theory.mixed_intro {c c' : Cl} {P : IProp I B GF}
    (h : ∀ G, T.Generated G → P ∗ G c ⊢ T.valid G c') : P ⊢ T.known c -∗ T.known c' :=
  wand_intro <| T.known_intro fun G hG => (sep_mono_right (hG.known_le c)).trans (h G hG)

/-! ### The local rules of an installed validity -/

variable [FragmentIn F A] (V : Validity L F) [ValidityIn T V]

/-- Coinduction at the claims of an installed validity: a family of resources gives the claims of
`ι` if it gives their validity at every generated knowledge that it gives them at. -/
theorem Theory.known_inject_cofix_map {α : Type _} (ι : α → Local F) {P : α → IProp I B GF}
    (h : ∀ G, T.Generated G → (∀ i, P i ⊢ G (Claim.inject (ι i))) →
      ∀ i, P i ⊢ V.valid Claim.inject G (ι i)) (i : α) :
    P i ⊢ T.known (Claim.inject (ι i)) :=
  T.known_cofix_map (fun i => Claim.inject (ι i)) (fun G hG hP i => by
    rw [T.valid_inject V]
    exact h G hG hP i) i

/-- Introduction at the claim of an installed validity. -/
theorem Theory.known_inject_intro {P : IProp I B GF} {a : Local F}
    (h : ∀ G, T.Generated G → P ⊢ V.valid Claim.inject G a) : P ⊢ T.known (Claim.inject a) :=
  T.known_intro fun G hG => by
    rw [T.valid_inject V]
    exact h G hG

/-- Introduction at the claim of an installed validity, with the recursive hypothesis. -/
theorem Theory.known_inject_cofix {P : IProp I B GF} {a : Local F}
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject a)) → P ⊢ V.valid Claim.inject G a) :
    P ⊢ T.known (Claim.inject a) :=
  T.known_cofix fun G hG hP => by
    rw [T.valid_inject V]
    exact h G hG hP

/-- Use at what is known: a known claim of an installed validity is valid at what is known. -/
theorem Theory.known_inject_elim (a : Local F) :
    T.known (Claim.inject a) ⊢ V.valid Claim.inject T.known a :=
  T.valid_inject V T.known a ▸ T.known_consistent (Claim.inject a)

/-- A known claim of an installed validity is valid at every generated knowledge, as consequence
proofs use it. -/
theorem Theory.Generated.known_inject_le_valid {T : Theory L} (V : Validity L F) [ValidityIn T V]
    {G : Know} (hG : T.Generated G) (a : Local F) :
    T.known (Claim.inject a) ⊢ V.valid Claim.inject G a :=
  T.valid_inject V G a ▸ hG.known_le_valid (Claim.inject a)

end Rules

/-! ## Preserving fitting -/

/-- The validity `V` preserves fitting at `Rank.succ r` with the injection `ι`: at a knowledge
that fits there, the validity of every local claim fits there. -/
def Validity.PreservesFits (V : Validity L F) (ι : Local F → Cl) : Prop :=
  ∀ G, FitsAll (Rank.succ r) G → ∀ a, Fits (Rank.succ r) (V.valid ι G a)

/-- Every validity of the theory preserves fitting at `Rank.succ r`, with the injection of its
slot. -/
class Theory.PreservesFits (T : Theory L) : Prop where
  /-- The validity at each slot preserves fitting. -/
  validity_preservesFits : ∀ i, (T.validity i).PreservesFits (fun a => ⟨i, a⟩)

section PreservesFits
variable (T : Theory L) [T.PreservesFits]

/-- The validity of a theory that preserves fitting gives, at a knowledge that fits at
`Rank.succ r`, a knowledge that fits there. -/
theorem Theory.fits_valid {G : Know} (hG : FitsAll (Rank.succ r) G) :
    FitsAll (Rank.succ r) (T.valid G) :=
  fun c => Theory.PreservesFits.validity_preservesFits c.1 G hG c.2

/-- Every generated knowledge of a theory that preserves fitting fits at `Rank.succ r`. -/
theorem Theory.fits_generated {G : Know} (hG : T.Generated G) : FitsAll (Rank.succ r) G :=
  NoStepIndex.fits_generated (fun _ => T.fits_valid) hG

/-- What is known fits at `Rank.succ r` when every validity of the theory preserves fitting
there. -/
theorem Theory.fits_known : FitsAll (Rank.succ r) T.known :=
  T.fits_generated T.generated_known

/-- The interpretation at what is known is stratified: an instance, so that rank inference on a
masked update at the decoder of what is known finds it. -/
instance Theory.interp_known_stratified : Stratified (L.interp T.known) :=
  L.stratified T.fits_known

end PreservesFits

/-! ## The masked update at a knowledge -/

/-- The masked update of a theory at the knowledge `G`: under the bound of its level, at the
decoder at `G`, from the mask `E₁` to the mask `E₂`. It depends on the level alone; it is named
after the theory, whose rules it states. -/
abbrev Theory.fupdAt [InvIn GF (Form S A)] (_ : Theory L) (G : Know) (E₁ E₂ : NSet Name)
    (P : IProp I B GF) : IProp I B GF :=
  fupd L.bound (L.dec G) E₁ E₂ P

end Formula
end NoStepIndex

end
