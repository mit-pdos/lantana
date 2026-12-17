import NoStepIndex.Model.Formula.Syntax
import NoStepIndex.Model.Knowledge.BIKnowledge
import NoStepIndex.Model.InvTower.FUpdLe

/-! # Judgments, theories and what is known

A judgment of a fragment (`Validity`) gives the validity of its local claims at a knowledge,
given the injection of the local claims into the keys. A theory (`Theory`) has a judgment at each
slot of `A`; its validity (`Theory.valid`) gives a key to the judgment of its slot, and what is
known (`Theory.known`) is the knowledge of `Model/Knowledge/Knowledge.lean` for that validity, one
for the whole assembly. A library states its judgment once and uses it wherever it is installed
(`ValidityIn`), through the local rules at the injected keys: introduction, coinduction, and use
at what is known. Support (`Theory.PreservesFits`) is a separate theorem: when every judgment
preserves fitting at `Rank.succ r`, what is known fits there (`Theory.fits_known`). See
`docs/two-foundations.md` §5.

## Main statements

`Theory.valid_inject`, `Theory.known_consistent`, `Theory.known_inject_cofix_map`,
`Theory.known_inject_elim`, `Theory.fits_known` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-! ## Judgments and theories -/

/-- A judgment of the fragment `F` at the level `L`: the validity of a local claim at a knowledge,
given the injection of the local claims into the keys. -/
structure Validity (L : Level S A B GF r) (F : Fragment.{max u v}) where
  /-- The validity of the local claim `a` at the knowledge `G`, with the injection `ι`. -/
  valid : (Local F → Cl) → Know → Local F → IProp I B GF

/-- A theory at the level `L`: a judgment of the fragment at each slot of `A`. -/
structure Theory (L : Level S A B GF r) where
  /-- The judgment at each slot. -/
  validity : (i : A.Slot) → Validity L (A.part i)

variable {L : Level S A B GF r} {F : Fragment.{max u v}}

/-- The validity of a theory: a key is valid by the judgment of its slot, which sees the
injection of that slot. -/
def Theory.valid (T : Theory L) (G : Know) (k : Cl) : IProp I B GF :=
  (T.validity k.1).valid (fun a => ⟨k.1, a⟩) G k.2

/-- The knowledges that the validity of the theory generates. -/
abbrev Theory.Generated (T : Theory L) (G : Know) : Prop :=
  Lattice.Generated T.valid G

/-- What is known in the theory: the meet of the knowledges that its validity generates. -/
def Theory.known (T : Theory L) : Know :=
  Lattice.known T.valid

/-- The dispatch law at a slot: the judgment of the slot, with the injection of the slot. -/
theorem Theory.valid_mk (T : Theory L) (G : Know) (i : A.Slot) (a : Local (A.part i)) :
    T.valid G ⟨i, a⟩ = (T.validity i).valid (fun z => ⟨i, z⟩) G a :=
  rfl

/-- The judgment `j` of the fragment `F` is installed in the theory `T`: it is the judgment of
the theory at the slot of `F`. -/
class ValidityIn (T : Theory L) [h : FragmentIn F A] (j : Validity L F) : Prop where
  /-- The judgment at the slot of the fragment is `j`. -/
  agrees : cast (congrArg (Validity L) h.eq_part) j = T.validity h.slot

/-- The local dispatch law: the validity at the claim of a local claim is that of the judgment
installed for its fragment, with the injection of the fragment. -/
theorem Theory.valid_inject (T : Theory L) [h : FragmentIn F A] (j : Validity L F)
    [hj : ValidityIn T j] (G : Know) (a : Local F) :
    T.valid G (Claim.inject a) = j.valid Claim.inject G a := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨e⟩ := hj
  simp only [cast_eq] at e
  subst e
  rfl

/-! ## The rules of what is known -/

section Rules
variable (T : Theory L)

/-- What is known is a global knowledge. -/
theorem Theory.generated_known : T.Generated T.known :=
  Lattice.generated_known

/-- The knowledge where every claim is `True` is global: a global knowledge need not be
consistent. -/
theorem Theory.generated_true : T.Generated fun _ => iprop(True) :=
  Lattice.generated_true

/-- What is known carries into every global knowledge. -/
theorem Theory.Generated.known_le {T : Theory L} {G : Know} (hG : T.Generated G) (k : Cl) :
    T.known k ⊢ G k :=
  Lattice.Generated.known_le hG k

/-- What is known is valid at every global knowledge. -/
theorem Theory.Generated.known_le_valid {T : Theory L} {G : Know} (hG : T.Generated G) (k : Cl) :
    T.known k ⊢ T.valid G k :=
  Lattice.Generated.known_le_apply hG k

/-- What is known is valid at what is known. -/
theorem Theory.known_consistent (k : Cl) : T.known k ⊢ T.valid T.known k :=
  T.generated_known.known_le_valid k

/-- Coinduction along a map into the keys, which may select different slots at different
indices. -/
theorem Theory.known_cofix_map {X : Type _} (k : X → Cl) {P : X → IProp I B GF}
    (h : ∀ G, T.Generated G → (∀ x, P x ⊢ G (k x)) → ∀ x, P x ⊢ T.valid G (k x)) (x : X) :
    P x ⊢ T.known (k x) :=
  NoStepIndex.Lattice.known_cofix_map k h x

/-- Introduction: what is valid at every global knowledge is known. -/
theorem Theory.known_intro {P : IProp I B GF} {k : Cl} (h : ∀ G, T.Generated G → P ⊢ T.valid G k) :
    P ⊢ T.known k :=
  NoStepIndex.Lattice.known_intro h

/-- Introduction with the recursive hypothesis: the claim at the global knowledge may be
assumed. -/
theorem Theory.known_cofix {P : IProp I B GF} {k : Cl}
    (h : ∀ G, T.Generated G → (P ⊢ G k) → P ⊢ T.valid G k) : P ⊢ T.known k :=
  NoStepIndex.Lattice.known_cofix h

/-- Introduction in a mixed position: `F ⊢ K k -∗ K k'` if at every global knowledge `G`, `F`
with `G k` gives the validity of `k'` at `G`. -/
theorem Theory.mixed_intro {k k' : Cl} {F : IProp I B GF}
    (h : ∀ G, T.Generated G → F ∗ G k ⊢ T.valid G k') : F ⊢ T.known k -∗ T.known k' :=
  wand_intro <| T.known_intro fun G hG => (sep_mono_right (hG.known_le k)).trans (h G hG)

/-! ### The local rules of an installed judgment -/

variable [h : FragmentIn F A] (j : Validity L F) [ValidityIn T j]

/-- Coinduction at the claims of an installed judgment: a family of resources gives the claims of
`k` if it gives their validity at every global knowledge that it gives them at. -/
theorem Theory.known_inject_cofix_map {X : Type _} (k : X → Local F) {P : X → IProp I B GF}
    (hv : ∀ G, T.Generated G → (∀ x, P x ⊢ G (Claim.inject (k x))) →
      ∀ x, P x ⊢ j.valid Claim.inject G (k x)) (x : X) :
    P x ⊢ T.known (Claim.inject (k x)) :=
  T.known_cofix_map (fun x => Claim.inject (k x)) (fun G hG hP x => by
    rw [T.valid_inject j]
    exact hv G hG hP x) x

/-- Introduction at the claim of an installed judgment. -/
theorem Theory.known_inject_intro {P : IProp I B GF} {a : Local F}
    (hv : ∀ G, T.Generated G → P ⊢ j.valid Claim.inject G a) : P ⊢ T.known (Claim.inject a) :=
  T.known_intro fun G hG => by
    rw [T.valid_inject j]
    exact hv G hG

/-- Introduction at the claim of an installed judgment, with the recursive hypothesis. -/
theorem Theory.known_inject_cofix {P : IProp I B GF} {a : Local F}
    (hv : ∀ G, T.Generated G → (P ⊢ G (Claim.inject a)) → P ⊢ j.valid Claim.inject G a) :
    P ⊢ T.known (Claim.inject a) :=
  T.known_cofix fun G hG hP => by
    rw [T.valid_inject j]
    exact hv G hG hP

/-- Use at what is known: a known claim of an installed judgment is valid at what is known. -/
theorem Theory.known_inject_elim (a : Local F) :
    T.known (Claim.inject a) ⊢ j.valid Claim.inject T.known a :=
  T.valid_inject j T.known a ▸ T.known_consistent (Claim.inject a)

/-- A known claim of an installed judgment is valid at every global knowledge, as consequence
proofs use it. -/
theorem Theory.Generated.known_inject_le_valid {T : Theory L} (j : Validity L F) [ValidityIn T j]
    {G : Know} (hG : T.Generated G) (a : Local F) :
    T.known (Claim.inject a) ⊢ j.valid Claim.inject G a :=
  T.valid_inject j G a ▸ hG.known_le_valid (Claim.inject a)

end Rules

/-! ## Support -/

/-- The judgment `j` preserves fitting at `Rank.succ r` with the injection `ι`: at a knowledge
that fits there, the validity of every local claim fits there. -/
def Validity.PreservesFits (j : Validity L F) (ι : Local F → Cl) : Prop :=
  ∀ G, FitsAll (Rank.succ r) G → ∀ a, Fits (Rank.succ r) (j.valid ι G a)

/-- Every judgment of the theory preserves fitting at `Rank.succ r`, with the injection of its
slot. -/
class Theory.PreservesFits (T : Theory L) : Prop where
  /-- The judgment at each slot preserves fitting. -/
  validity_preservesFits : ∀ i, (T.validity i).PreservesFits (fun a => ⟨i, a⟩)

section Support
variable (T : Theory L) [T.PreservesFits]

/-- The validity of a supported theory preserves fitting at `Rank.succ r`. -/
theorem Theory.fits_valid {G : Know} (hG : FitsAll (Rank.succ r) G) :
    FitsAll (Rank.succ r) (T.valid G) :=
  fun k => Theory.PreservesFits.validity_preservesFits k.1 G hG k.2

/-- Every global knowledge of a supported theory fits at `Rank.succ r`. -/
theorem Theory.fits_generated {G : Know} (hG : T.Generated G) : FitsAll (Rank.succ r) G :=
  NoStepIndex.fits_generated (fun _ => T.fits_valid) hG

/-- What is known fits at `Rank.succ r` when every judgment of the theory preserves fitting
there. -/
theorem Theory.fits_known : FitsAll (Rank.succ r) T.known :=
  T.fits_generated T.generated_known

/-- The interpretation at what is known is stratified: an instance, so that rank inference on a
masked update at the decoder of what is known finds it. -/
instance Theory.interp_known_stratified : Stratified (L.interp T.known) :=
  L.stratified T.fits_known

end Support

/-! ## Two levels -/

variable [InvIn GF (Form S A)]

/-- A level `L'` at a higher rank whose formulas of the ranks below `Rank.succ r` read as `L` reads
them at `K` extends the world of `L` at `K`, at every knowledge of `L'`. -/
theorem Level.fupdLe (L : Level S A B GF r) {r' : I} (L' : Level S A B GF r') (hr : r < r')
    {K : Know} (hrest : ∀ s, s < Rank.succ r → ∀ u, L'.rest s u ⊣⊢ L.interp K s u)
    (G : Claim S A (Carrier B GF r') → IProp I B GF) :
    FUpdLe L.domain (L.dec K) L'.domain (L'.dec G) :=
  fupdLe_below_dec (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) fun s hs u =>
    have hne : s ≠ r' := Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.lt_succ_iff.1 hs) hr)
    L'.interp_of_ne G hne u ▸ (hrest s hs u).symm

end Formula
end NoStepIndex

end
