import NoStepIndex.Model.Formula.Syntax
import NoStepIndex.Model.Knowledge.BIKnowledge
import NoStepIndex.Model.InvTower.WorldOrder

/-! # Judgments, theories and what is known

A judgment of a fragment (`Judgment`) gives the validity of its local claims at a knowledge,
given the injection of the local claims into the keys. A theory (`Theory`) has a judgment at each
slot of `A`; its validity (`Theory.valid`) gives a key to the judgment of its slot, and what is
known (`Theory.known`) is the knowledge of `Model/Knowledge/Knowledge.lean` for that validity, one
for the whole assembly. A library states its judgment once and uses it wherever it is installed
(`JudgmentIn`), through the local rules at the injected keys: introduction, coinduction, and use
at what is known. Support (`Theory.Supported`) is a separate theorem: when every judgment
preserves fitting at `Rank.succ r`, what is known fits there (`Theory.fits_known`). See
`docs/two-foundations.md` §5.

## Main statements

`Theory.valid_inject`, `Theory.known_consistent`, `Theory.known_inject_coind`,
`Theory.known_inject_elim`, `Theory.fits_known` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v w x

/-! ## Replacing the keys of one fragment -/

section Replace
variable {S A : Signature.{x}} {X : Type x} {Y : Sort w} {F : Fragment.{x}}

open Classical in
/-- The family that is `P` at the claims of the fragment `F`, through its injection, and `G` at
the claims of the other slots. The test of the slot is classical. -/
def replaceLocal [h : FragmentIn F A] (G : Claim S A X → Y) (P : Args F X (Form S A X) → Y) :
    Claim S A X → Y := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact fun k => if hk : k.1 = i then P (hk ▸ k.2) else G k

/-- At an injected claim the replaced family is `P`. -/
theorem replaceLocal_inject [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) (a : Args F X (Form S A X)) :
    replaceLocal G P (Claim.inject a) = P a := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact dite_eq_left rfl

/-- At a claim of another slot the replaced family is `G`. -/
theorem replaceLocal_of_ne [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) {k : Claim S A X} (hk : k.1 ≠ h.slot) :
    replaceLocal G P k = G k := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact dite_eq_right hk

end Replace

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-! ## Judgments and theories -/

/-- A judgment of the fragment `F` at the level `L`: the validity of a local claim at a knowledge,
given the injection of the local claims into the keys. -/
structure Judgment (L : Level S A B GF r) (F : Fragment.{max u v}) where
  /-- The validity of the local claim `a` at the knowledge `G`, with the injection `ι`. -/
  valid : (Local F → Key) → Know → Local F → IProp I B GF

/-- A theory at the level `L`: a judgment of the fragment at each slot of `A`. -/
structure Theory (L : Level S A B GF r) where
  /-- The judgment at each slot. -/
  rule : (i : A.Slot) → Judgment L (A.part i)

variable {L : Level S A B GF r} {F : Fragment.{max u v}}

/-- The validity of a theory: a key is valid by the judgment of its slot, which sees the
injection of that slot. -/
def Theory.valid (T : Theory L) (G : Know) (k : Key) : IProp I B GF :=
  (T.rule k.1).valid (fun a => ⟨k.1, a⟩) G k.2

/-- The knowledges that the validity of the theory generates. -/
abbrev Theory.Global (T : Theory L) (G : Know) : Prop :=
  Lattice.Generated T.valid G

/-- What is known in the theory: the meet of the knowledges that its validity generates. -/
def Theory.known (T : Theory L) : Know :=
  Lattice.known T.valid

/-- The dispatch law at a slot: the judgment of the slot, with the injection of the slot. -/
theorem Theory.valid_mk (T : Theory L) (G : Know) (i : A.Slot) (a : Local (A.part i)) :
    T.valid G ⟨i, a⟩ = (T.rule i).valid (fun z => ⟨i, z⟩) G a :=
  rfl

/-- The judgment `j` of the fragment `F` is installed in the theory `T`: it is the judgment of
the theory at the slot of `F`. -/
class JudgmentIn (T : Theory L) [h : FragmentIn F A] (j : Judgment L F) : Prop where
  /-- The judgment at the slot of the fragment is `j`. -/
  agrees : cast (congrArg (Judgment L) h.atSlot) j = T.rule h.slot

/-- The local dispatch law: the validity at the claim of a local claim is that of the judgment
installed for its fragment, with the injection of the fragment. -/
theorem Theory.valid_inject (T : Theory L) [h : FragmentIn F A] (j : Judgment L F)
    [hj : JudgmentIn T j] (G : Know) (a : Local F) :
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
theorem Theory.global_known : T.Global T.known :=
  Lattice.generated_known

/-- The knowledge where every claim is `True` is global: a global knowledge need not be
consistent. -/
theorem Theory.global_true : T.Global fun _ => iprop(True) :=
  Lattice.generated_true

/-- What is known carries into every global knowledge. -/
theorem Theory.Global.known_le {T : Theory L} {G : Know} (hG : T.Global G) (k : Key) :
    T.known k ⊢ G k :=
  Lattice.Generated.known_le hG k

/-- What is known is valid at every global knowledge. -/
theorem Theory.Global.known_le_valid {T : Theory L} {G : Know} (hG : T.Global G) (k : Key) :
    T.known k ⊢ T.valid G k :=
  Lattice.Generated.known_le_apply hG k

/-- What is known is valid at what is known. -/
theorem Theory.known_consistent (k : Key) : T.known k ⊢ T.valid T.known k :=
  T.global_known.known_le_valid k

/-- Coinduction along a map into the keys, which may select different slots at different
indices. -/
theorem Theory.known_coind_map {X : Type _} (k : X → Key) {P : X → IProp I B GF}
    (h : ∀ G, T.Global G → (∀ x, P x ⊢ G (k x)) → ∀ x, P x ⊢ T.valid G (k x)) (x : X) :
    P x ⊢ T.known (k x) :=
  NoStepIndex.known_coind_map k h x

/-- Introduction: what is valid at every global knowledge is known. -/
theorem Theory.known_intro {P : IProp I B GF} {k : Key} (h : ∀ G, T.Global G → P ⊢ T.valid G k) :
    P ⊢ T.known k :=
  NoStepIndex.known_intro h

/-- Introduction with the recursive hypothesis: the claim at the global knowledge may be
assumed. -/
theorem Theory.known_fix {P : IProp I B GF} {k : Key}
    (h : ∀ G, T.Global G → (P ⊢ G k) → P ⊢ T.valid G k) : P ⊢ T.known k :=
  NoStepIndex.known_fix h

/-! ### The local rules of an installed judgment -/

variable [h : FragmentIn F A] (j : Judgment L F) [JudgmentIn T j]

/-- Coinduction at the claims of an installed judgment: a family of resources gives the claims of
`k` if it gives their validity at every global knowledge that it gives them at. -/
theorem Theory.known_inject_coind {X : Type _} (k : X → Local F) {P : X → IProp I B GF}
    (hv : ∀ G, T.Global G → (∀ x, P x ⊢ G (Claim.inject (k x))) →
      ∀ x, P x ⊢ j.valid Claim.inject G (k x)) (x : X) :
    P x ⊢ T.known (Claim.inject (k x)) :=
  T.known_coind_map (fun x => Claim.inject (k x)) (fun G hG hP x => by
    rw [T.valid_inject j]
    exact hv G hG hP x) x

/-- Introduction at the claim of an installed judgment. -/
theorem Theory.known_inject_intro {P : IProp I B GF} {a : Local F}
    (hv : ∀ G, T.Global G → P ⊢ j.valid Claim.inject G a) : P ⊢ T.known (Claim.inject a) :=
  T.known_intro fun G hG => by
    rw [T.valid_inject j]
    exact hv G hG

/-- Introduction at the claim of an installed judgment, with the recursive hypothesis. -/
theorem Theory.known_inject_fix {P : IProp I B GF} {a : Local F}
    (hv : ∀ G, T.Global G → (P ⊢ G (Claim.inject a)) → P ⊢ j.valid Claim.inject G a) :
    P ⊢ T.known (Claim.inject a) :=
  T.known_fix fun G hG hP => by
    rw [T.valid_inject j]
    exact hv G hG hP

/-- Use at what is known: a known claim of an installed judgment is valid at what is known. -/
theorem Theory.known_inject_elim (a : Local F) :
    T.known (Claim.inject a) ⊢ j.valid Claim.inject T.known a :=
  T.valid_inject j T.known a ▸ T.known_consistent (Claim.inject a)

/-- A known claim of an installed judgment is valid at every global knowledge, as consequence
proofs use it. -/
theorem Theory.Global.known_inject_le_valid {T : Theory L} (j : Judgment L F) [JudgmentIn T j]
    {G : Know} (hG : T.Global G) (a : Local F) :
    T.known (Claim.inject a) ⊢ j.valid Claim.inject G a :=
  T.valid_inject j G a ▸ hG.known_le_valid (Claim.inject a)

end Rules

/-! ## Support -/

/-- The judgment `j` preserves fitting at `Rank.succ r` with the injection `ι`: at a knowledge
that fits there, the validity of every local claim fits there. -/
def Judgment.Supported (j : Judgment L F) (ι : Local F → Key) : Prop :=
  ∀ G, FitsAll (Rank.succ r) G → ∀ a, Fits (Rank.succ r) (j.valid ι G a)

/-- Every judgment of the theory preserves fitting at `Rank.succ r`, with the injection of its
slot. -/
class Theory.Supported (T : Theory L) : Prop where
  /-- The judgment at each slot preserves fitting. -/
  slot : ∀ i, (T.rule i).Supported (fun a => ⟨i, a⟩)

section Support
variable (T : Theory L) [T.Supported]

/-- The validity of a supported theory preserves fitting at `Rank.succ r`. -/
theorem Theory.fits_valid {G : Know} (hG : FitsAll (Rank.succ r) G) :
    FitsAll (Rank.succ r) (T.valid G) :=
  fun k => Theory.Supported.slot k.1 G hG k.2

/-- Every global knowledge of a supported theory fits at `Rank.succ r`. -/
theorem Theory.fits_global {G : Know} (hG : T.Global G) : FitsAll (Rank.succ r) G :=
  fits_generated (fun _ => T.fits_valid) hG

/-- What is known fits at `Rank.succ r` when every judgment of the theory preserves fitting
there. -/
theorem Theory.fits_known : FitsAll (Rank.succ r) T.known :=
  T.fits_global T.global_known

/-- The interpretation at what is known is stratified: an instance, so that rank inference on a
masked update at the decoder of what is known finds it. -/
instance Theory.stratified_known : Stratified (L.interp T.known) :=
  L.stratified T.fits_known

end Support

/-! ## Two levels -/

variable [InvIn GF (Form S A)]

/-- A level `L'` at a higher rank whose formulas of the ranks below `Rank.succ r` read as `L` reads
them at `K` extends the world of `L` at `K`, at every knowledge of `L'`. -/
theorem Level.subWorld (L : Level S A B GF r) {r' : I} (L' : Level S A B GF r') (hr : r < r')
    {K : Know} (hrest : ∀ s, s < Rank.succ r → ∀ u, L'.rest s u ⊣⊢ L.interp K s u)
    (G : Claim S A (Carrier B GF r') → IProp I B GF) :
    SubWorld L.domain (L.dec K) L'.domain (L'.dec G) :=
  subWorld_below_dec (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) fun s hs u =>
    have hne : s ≠ r' := Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.lt_succ_iff.1 hs) hr)
    L'.interp_of_ne G hne u ▸ (hrest s hs u).symm

end Formula
end NoStepIndex

end
