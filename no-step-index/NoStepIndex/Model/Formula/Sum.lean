module

public import NoStepIndex.Model.Formula.Single

/-! # Sums of signatures

The composition of the libraries of the formula layer, the counterpart for the syntax of the
product of ghost state `GProd`. The sum `S₁ ⊕ₛ S₂` has the slots of both, and instance search
finds a fragment of either part in it. The families of algebras and validities of a part
(`Algebras`, `Validities`) are stated at the whole, so that a family of the whole is a level or a
theory that installs each of its members. A library declares its algebra or validity
(`AlgebraFor`, `ValidityFor`), so that the level and the theory that a client names by its
signatures alone are found (`Level.declared`, `Theory.declared`). See `docs/two-foundations.md` §5.
-/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI

universe u v x

/-! ## The sum of two signatures -/

/-- The sum of two signatures: the slots of both, each with its fragment. A definition, not an
abbreviation, so that instance search keys the membership in a sum on it. -/
def Signature.sum (S₁ S₂ : Signature.{x}) : Signature.{x} :=
  ⟨S₁.Slot ⊕ S₂.Slot, Sum.elim S₁.part S₂.part⟩

@[inherit_doc] infixr:65 " ⊕ₛ " => Signature.sum

/-- When a fragment is in both parts, instance search finds it in the right one, which it tries
first. Fragments are compared as terms: a library gives its fragment an operation type of its own,
so that no other library shares its slot. -/
instance FragmentIn.left {F : Fragment.{x}} {S₁ S₂ : Signature.{x}} [h : FragmentIn F S₁] :
    FragmentIn F (S₁ ⊕ₛ S₂) :=
  ⟨.inl h.slot, h.eq_part⟩

instance FragmentIn.right {F : Fragment.{x}} {S₁ S₂ : Signature.{x}} [h : FragmentIn F S₂] :
    FragmentIn F (S₁ ⊕ₛ S₂) :=
  ⟨.inr h.slot, h.eq_part⟩

/-- The signature with no slot: a part that adds no fragment to a sum. -/
abbrev Signature.none : Signature.{x} :=
  ⟨Empty, nofun⟩

/-! ## The algebras of a part -/

section Algebras
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}
  {P P₁ P₂ : Signature.{max u v}} {F : Fragment.{max u v}}

/-- The algebras of the fragments of the part `P`, at the whole signatures `S A`. -/
abbrev Algebras (S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I)
    (P : Signature.{max u v}) : Type (max u v) :=
  (i : P.Slot) → Algebra S A B GF r (P.part i)

/-- The algebras of a sum of parts: those of each part. -/
def Algebras.sum (algs₁ : Algebras S A B GF r P₁) (algs₂ : Algebras S A B GF r P₂) :
    Algebras S A B GF r (P₁ ⊕ₛ P₂)
  | .inl i => algs₁ i
  | .inr i => algs₂ i

/-- The algebras of the part with the one fragment `F`: its algebra. -/
abbrev Algebras.single (alg : Algebra S A B GF r F) : Algebras S A B GF r (Signature.single F) :=
  fun _ => alg

/-- The algebras of the part with no fragment. -/
abbrev Algebras.none : Algebras S A B GF r Signature.none :=
  nofun

/-- The algebra `alg` of the fragment `F` is the one of the family `algs` at the slot of `F`. -/
class AlgebraOf (algs : Algebras S A B GF r P) [h : FragmentIn F P]
    (alg : Algebra S A B GF r F) : Prop where
  /-- The algebra of the family at the slot of the fragment is `alg`. -/
  agrees : cast (congrArg (Algebra S A B GF r) h.eq_part) alg = algs h.slot

instance AlgebraOf.single {alg : Algebra S A B GF r F} :
    AlgebraOf (Algebras.single alg) alg :=
  ⟨rfl⟩

instance AlgebraOf.left [FragmentIn F P₁] {algs₁ : Algebras S A B GF r P₁}
    {algs₂ : Algebras S A B GF r P₂} {alg : Algebra S A B GF r F} [h : AlgebraOf algs₁ alg] :
    AlgebraOf (algs₁.sum algs₂) alg :=
  ⟨h.agrees⟩

instance AlgebraOf.right [FragmentIn F P₂] {algs₁ : Algebras S A B GF r P₁}
    {algs₂ : Algebras S A B GF r P₂} {alg : Algebra S A B GF r F} [h : AlgebraOf algs₂ alg] :
    AlgebraOf (algs₁.sum algs₂) alg :=
  ⟨h.agrees⟩

instance Level.ground_algebraIn [FragmentIn F S] {algs : Algebras S A B GF r S}
    {alg : Algebra S A B GF r F} [h : AlgebraOf algs alg] : AlgebraIn (Level.ground algs) alg :=
  ⟨h.agrees⟩

end Algebras

/-! ## The validities of a part -/

section Validities
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}
  {P P₁ P₂ : Signature.{max u v}} {F : Fragment.{max u v}}

/-- The validities of the fragments of the part `P` at the level `L`. -/
abbrev Validities (L : Level S A B GF r) (P : Signature.{max u v}) : Type (max u v) :=
  (i : P.Slot) → Validity L (P.part i)

/-- The validities of a sum of parts: those of each part. -/
def Validities.sum (vals₁ : Validities L P₁) (vals₂ : Validities L P₂) :
    Validities L (P₁ ⊕ₛ P₂)
  | .inl i => vals₁ i
  | .inr i => vals₂ i

/-- The validities of the part with the one fragment `F`: its validity. -/
abbrev Validities.single (V : Validity L F) : Validities L (Signature.single F) :=
  fun _ => V

/-- The validities of the part with no fragment. -/
abbrev Validities.none : Validities L Signature.none :=
  nofun

/-- The theory of a family of the whole ask signature: its validities. -/
abbrev Validities.theory (vals : Validities L A) : Theory L :=
  ⟨vals⟩

/-- The validity `V` of the fragment `F` is the one of the family `vals` at the slot of `F`. -/
class ValidityOf (vals : Validities L P) [h : FragmentIn F P] (V : Validity L F) : Prop where
  /-- The validity of the family at the slot of the fragment is `V`. -/
  agrees : cast (congrArg (Validity L) h.eq_part) V = vals h.slot

instance ValidityOf.single {V : Validity L F} : ValidityOf (Validities.single V) V :=
  ⟨rfl⟩

instance ValidityOf.left [FragmentIn F P₁] {vals₁ : Validities L P₁} {vals₂ : Validities L P₂}
    {V : Validity L F} [h : ValidityOf vals₁ V] : ValidityOf (vals₁.sum vals₂) V :=
  ⟨h.agrees⟩

instance ValidityOf.right [FragmentIn F P₂] {vals₁ : Validities L P₁} {vals₂ : Validities L P₂}
    {V : Validity L F} [h : ValidityOf vals₂ V] : ValidityOf (vals₁.sum vals₂) V :=
  ⟨h.agrees⟩

instance Validities.theory_validityIn [FragmentIn F A] {vals : Validities L A} {V : Validity L F}
    [h : ValidityOf vals V] : ValidityIn vals.theory V :=
  ⟨h.agrees⟩

/-! ### Preserving fitting -/

/-- The validity `V` preserves fitting at `Rank.succ r` with every injection, whatever slot it is
installed at. A class, so that the fitting of a family is found. -/
class Validity.PreservesFitsAll (V : Validity L F) : Prop where
  /-- The validity preserves fitting with every injection. -/
  preservesFits : ∀ ι, V.PreservesFits ι

/-- Every validity of the family preserves fitting with every injection, since a part does not
know the injection of its slot in the whole ask signature. -/
class Validities.PreservesFitsAll (vals : Validities L P) : Prop where
  /-- The validity at each slot preserves fitting with every injection. -/
  validity_preservesFitsAll : ∀ i, (vals i).PreservesFitsAll

instance Validities.PreservesFitsAll.single {V : Validity L F} [h : V.PreservesFitsAll] :
    (Validities.single V).PreservesFitsAll :=
  ⟨fun _ => h⟩

instance Validities.PreservesFitsAll.none : (Validities.none (L := L)).PreservesFitsAll :=
  ⟨nofun⟩

instance Validities.PreservesFitsAll.sum {vals₁ : Validities L P₁} {vals₂ : Validities L P₂}
    [h₁ : vals₁.PreservesFitsAll] [h₂ : vals₂.PreservesFitsAll] :
    (vals₁.sum vals₂).PreservesFitsAll :=
  ⟨fun
    | .inl i => h₁.validity_preservesFitsAll i
    | .inr i => h₂.validity_preservesFitsAll i⟩

instance Validities.theory_preservesFits {vals : Validities L A} [h : vals.PreservesFitsAll] :
    vals.theory.PreservesFits :=
  ⟨fun i => (h.validity_preservesFitsAll i).preservesFits _⟩

end Validities

/-! ## The families that the libraries declare

The algebra and the validity are `outParam`s, so that instance search writes the family of a
signature as a term of sums. A library whose validity depends on more than the level declares none.
-/

section Declared
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {r : I} {S A P₁ P₂ : Signature.{max u v}} {F : Fragment.{max u v}}

/-- The library of the fragment `F` declares `alg` its algebra at the signatures `S A`. -/
class AlgebraFor (F : Fragment.{max u v}) (S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I)
    (alg : outParam (Algebra S A B GF r F)) : Prop

/-- The algebras of the part `P` are the ones that the libraries of its fragments declare. -/
class AlgebrasFor (P S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I)
    (algs : outParam (Algebras S A B GF r P)) : Prop

instance AlgebrasFor.single {alg : Algebra S A B GF r F} [AlgebraFor F S A B GF r alg] :
    AlgebrasFor (Signature.single F) S A B GF r (.single alg) :=
  ⟨⟩

instance AlgebrasFor.none : AlgebrasFor Signature.none S A B GF r .none :=
  ⟨⟩

instance AlgebrasFor.sum {algs₁ : Algebras S A B GF r P₁} {algs₂ : Algebras S A B GF r P₂}
    [AlgebrasFor P₁ S A B GF r algs₁] [AlgebrasFor P₂ S A B GF r algs₂] :
    AlgebrasFor (P₁ ⊕ₛ P₂) S A B GF r (algs₁.sum algs₂) :=
  ⟨⟩

/-- The library of the fragment `F` declares `V` its validity at the level `L`. -/
class ValidityFor (F : Fragment.{max u v}) (L : Level S A B GF r)
    (V : outParam (Validity L F)) : Prop

/-- The validities of the part `P` are the ones that the libraries of its fragments declare. -/
class ValiditiesFor (P : Signature.{max u v}) (L : Level S A B GF r)
    (vals : outParam (Validities L P)) : Prop

instance ValiditiesFor.single {L : Level S A B GF r} {V : Validity L F} [ValidityFor F L V] :
    ValiditiesFor (Signature.single F) L (.single V) :=
  ⟨⟩

instance ValiditiesFor.none {L : Level S A B GF r} : ValiditiesFor Signature.none L .none :=
  ⟨⟩

instance ValiditiesFor.sum {L : Level S A B GF r} {vals₁ : Validities L P₁}
    {vals₂ : Validities L P₂} [ValiditiesFor P₁ L vals₁] [ValiditiesFor P₂ L vals₂] :
    ValiditiesFor (P₁ ⊕ₛ P₂) L (vals₁.sum vals₂) :=
  ⟨⟩

/-- The ground level whose algebras the libraries of the fragments of `S` declare. -/
abbrev Level.declared (S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I)
    {algs : Algebras S A B GF r S} [AlgebrasFor S S A B GF r algs] : Level S A B GF r :=
  Level.ground algs

/-- The theory whose validities the libraries of the fragments of `A` declare. -/
abbrev Theory.declared (L : Level S A B GF r) {vals : Validities L A} [ValiditiesFor A L vals] :
    Theory L :=
  vals.theory

end Declared

end Formula
end NoStepIndex

end
