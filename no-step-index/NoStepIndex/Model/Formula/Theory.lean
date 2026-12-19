module

public import NoStepIndex.Model.Formula.Syntax
public import NoStepIndex.Model.Knowledge.BIKnowledge

/-! # Validities, theories and what is known

A theory (`Theory`) has a validity of the local claims of each fragment of `A`, and what is known
in it (`Theory.known`) is consistent knowledge for all its slots at once. A library states its
validity once and uses it wherever it is installed (`ValidityIn`). When every validity preserves
fitting at `Rank.succ r`, what is known fits there. See `docs/two-foundations.md` §5.

## Main statements
`Theory.valid_inject`, `Theory.known_inject_cofix_map`, `Theory.fits_known` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

/-! ## Validities and theories -/

/-- A validity of the fragment `F` at the level `L`, given the injection of its local claims. -/
structure Validity (L : Level S A B GF r) (F : Fragment.{max u v}) where
  /-- The validity of the local claim `a` at the knowledge `G`, with the injection `ι`. -/
  valid : (L.Local F → L.Claim) → L.Know → L.Local F → IProp I B GF

/-- A theory at the level `L`: a validity of the fragment at each slot of `A`. -/
structure Theory (L : Level S A B GF r) where
  /-- The validity at each slot. -/
  validity : (i : A.Slot) → Validity L (A.part i)

variable {L : Level S A B GF r} {F : Fragment.{max u v}}

/-- The validity of a theory: a claim is valid by the validity of its slot. -/
def Theory.valid (T : Theory L) (G : L.Know) (c : L.Claim) : IProp I B GF :=
  (T.validity c.1).valid (fun a => ⟨c.1, a⟩) G c.2

/-- The knowledges that the validity of the theory generates. -/
abbrev Theory.Generated (T : Theory L) (G : L.Know) : Prop :=
  Lattice.Generated T.valid G

/-- What is known in the theory: the meet of the knowledges that its validity generates. -/
def Theory.known (T : Theory L) : L.Know :=
  Lattice.known T.valid

/-- The validity `V` of the fragment `F` is the validity of the theory `T` at the slot of `F`. -/
class ValidityIn (T : Theory L) [h : FragmentIn F A] (V : Validity L F) : Prop where
  /-- The validity at the slot of the fragment is `V`. -/
  agrees : cast (congrArg (Validity L) h.eq_part) V = T.validity h.slot

/-- The local dispatch law: a local claim is valid by the validity installed for its fragment. -/
theorem Theory.valid_inject (T : Theory L) [h : FragmentIn F A] (V : Validity L F)
    [hV : ValidityIn T V] (G : L.Know) (a : L.Local F) :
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

theorem Theory.generated_known : T.Generated T.known :=
  Lattice.generated_known

theorem Theory.generated_true : T.Generated fun _ => iprop(True) :=
  Lattice.generated_true

theorem Theory.Generated.known_le {T : Theory L} {G : L.Know} (hG : T.Generated G)
    (c : L.Claim) : T.known c ⊢ G c :=
  Lattice.Generated.known_le hG c

theorem Theory.Generated.known_le_valid {T : Theory L} {G : L.Know} (hG : T.Generated G)
    (c : L.Claim) : T.known c ⊢ T.valid G c :=
  Lattice.Generated.known_le_apply hG c

theorem Theory.known_consistent (c : L.Claim) : T.known c ⊢ T.valid T.known c :=
  T.generated_known.known_le_valid c

/-- The map may select different slots at different indices. -/
theorem Theory.known_cofix_map {α : Type _} (ι : α → L.Claim) {P : α → IProp I B GF}
    (h : ∀ G, T.Generated G → (∀ i, P i ⊢ G (ι i)) → ∀ i, P i ⊢ T.valid G (ι i)) (i : α) :
    P i ⊢ T.known (ι i) :=
  NoStepIndex.Lattice.known_cofix_map ι h i

theorem Theory.known_intro {P : IProp I B GF} {c : L.Claim}
    (h : ∀ G, T.Generated G → P ⊢ T.valid G c) : P ⊢ T.known c :=
  NoStepIndex.Lattice.known_intro h

theorem Theory.known_cofix {P : IProp I B GF} {c : L.Claim}
    (h : ∀ G, T.Generated G → (P ⊢ G c) → P ⊢ T.valid G c) : P ⊢ T.known c :=
  NoStepIndex.Lattice.known_cofix h

theorem Theory.mixed_intro {c c' : L.Claim} {P : IProp I B GF}
    (h : ∀ G, T.Generated G → P ∗ G c ⊢ T.valid G c') : P ⊢ T.known c -∗ T.known c' :=
  wand_intro <| T.known_intro fun G hG => (sep_mono_right (hG.known_le c)).trans (h G hG)

/-! ### The local rules of an installed validity -/

variable [FragmentIn F A] (V : Validity L F) [ValidityIn T V]

theorem Theory.known_inject_cofix_map {α : Type _} (ι : α → L.Local F) {P : α → IProp I B GF}
    (h : ∀ G, T.Generated G → (∀ i, P i ⊢ G (Claim.inject (ι i))) →
      ∀ i, P i ⊢ V.valid Claim.inject G (ι i)) (i : α) :
    P i ⊢ T.known (Claim.inject (ι i)) :=
  T.known_cofix_map (fun i => Claim.inject (ι i)) (fun G hG hP i => by
    rw [T.valid_inject V]
    exact h G hG hP i) i

theorem Theory.known_inject_intro {P : IProp I B GF} {a : L.Local F}
    (h : ∀ G, T.Generated G → P ⊢ V.valid Claim.inject G a) : P ⊢ T.known (Claim.inject a) :=
  T.known_intro fun G hG => by
    rw [T.valid_inject V]
    exact h G hG

theorem Theory.known_inject_cofix {P : IProp I B GF} {a : L.Local F}
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject a)) → P ⊢ V.valid Claim.inject G a) :
    P ⊢ T.known (Claim.inject a) :=
  T.known_cofix fun G hG hP => by
    rw [T.valid_inject V]
    exact h G hG hP

theorem Theory.known_inject_elim (a : L.Local F) :
    T.known (Claim.inject a) ⊢ V.valid Claim.inject T.known a :=
  T.valid_inject V T.known a ▸ T.known_consistent (Claim.inject a)

theorem Theory.Generated.known_inject_le_valid {T : Theory L} (V : Validity L F) [ValidityIn T V]
    {G : L.Know} (hG : T.Generated G) (a : L.Local F) :
    T.known (Claim.inject a) ⊢ V.valid Claim.inject G a :=
  T.valid_inject V G a ▸ hG.known_le_valid (Claim.inject a)

end Rules

/-! ## Preserving fitting -/

/-- The validity `V` preserves fitting at `Rank.succ r`, at the knowledges that fit there. -/
def Validity.PreservesFits (V : Validity L F) (ι : L.Local F → L.Claim) : Prop :=
  ∀ G, FitsAll (Rank.succ r) G → ∀ a, Fits (Rank.succ r) (V.valid ι G a)

/-- Every validity of the theory preserves fitting, with the injection of its slot. -/
class Theory.PreservesFits (T : Theory L) : Prop where
  /-- The validity at each slot preserves fitting. -/
  validity_preservesFits : ∀ i, (T.validity i).PreservesFits (fun a => ⟨i, a⟩)

section PreservesFits
variable (T : Theory L) [T.PreservesFits]

theorem Theory.fits_valid {G : L.Know} (hG : FitsAll (Rank.succ r) G) :
    FitsAll (Rank.succ r) (T.valid G) :=
  fun c => Theory.PreservesFits.validity_preservesFits c.1 G hG c.2

theorem Theory.fits_generated {G : L.Know} (hG : T.Generated G) : FitsAll (Rank.succ r) G :=
  NoStepIndex.fits_generated (fun _ => T.fits_valid) hG

theorem Theory.fits_known : FitsAll (Rank.succ r) T.known :=
  T.fits_generated T.generated_known

/-- So that rank inference on a masked update at the decoder of what is known finds it. -/
instance Theory.interp_known_stratified : Stratified (L.interp T.known) :=
  L.stratified T.fits_known

end PreservesFits

end Formula
end NoStepIndex

end
