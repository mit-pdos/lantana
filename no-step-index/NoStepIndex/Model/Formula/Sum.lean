module

public import NoStepIndex.Model.Formula.Single

/-! # Sums of signatures

The composition of the libraries of the formula layer: for the syntax, the counterpart of the
product of constructors of ghost state (`GProd`, `Model/Ghost/In.lean`). The sum of two signatures
(`Signature.sum`, written `S₁ ⊕ₛ S₂`) has the slots of both, and instance search finds a fragment
of either part in it (`FragmentIn.left`, `FragmentIn.right`); `Signature.none` has no slot.

A library states the algebra of its fragment at every pair of signatures and its validity at
every level, so the families of a part are stated at the whole: the algebras of the fragments of a
part at the signatures `S A` (`Algebras`) and the validities of the fragments of a part at a level
(`Validities`), each with its sum, the family of one fragment and that of none. A family of the
whole node signature is the algebras of a level (`Level.ground`, `Level.above`), which installs
each algebra of the family (`Level.ground_algebraIn`, `Level.above_algebraIn`, from `AlgebraOf`);
a family of the whole ask signature is a theory (`Validities.theory`), which installs each
validity of the family (`Validities.theory_validityIn`, from `ValidityOf`). The installation of a
library whose arguments instance search finds is the membership of its algebra or its validity,
by a reducible name (`Handles`, `Updates`); one with an `outParam` is a class that takes a line per
level (`Connectives`). A validity that preserves fitting with every injection
(`Validity.PreservesFitsAll`) declares so once, and the theory of a family of such validities
preserves fitting (`Validities.theory_preservesFits`). The instances that close a class under the
parts are named after the class and the part (`AlgebraOf.single`, `ValidityOf.left`,
`Validities.PreservesFitsAll.sum`). The one-part case is the signature of
`Model/Formula/Single.lean`, and the theory of one validity `V` is `(Validities.single V).theory`.

A library also declares its algebra or its validity as the one of its fragment (`AlgebraFor`,
`ValidityFor`), and the families of a signature are found from these declarations
(`AlgebrasFor`, `ValiditiesFor`): the level and the theory that a client names by its signatures
alone are `Level.declared` and `Theory.declared`. See `docs/two-foundations.md` §5.

## Main definitions

`Signature.sum`, `Algebras`, `Validities`, `Level.declared`, `Theory.declared`

## Main statements

`Level.ground_algebraIn`, `Validities.theory_validityIn`, `Validities.theory_preservesFits` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v x

/-! ## The sum of two signatures -/

/-- The sum of two signatures: the slots of both, each with its fragment. A definition, not an
abbreviation, so that instance search keys the membership in a sum on it. -/
def Signature.sum (S₁ S₂ : Signature.{x}) : Signature.{x} :=
  ⟨S₁.Slot ⊕ S₂.Slot, Sum.elim S₁.part S₂.part⟩

@[inherit_doc] infixr:65 " ⊕ₛ " => Signature.sum

/-- A fragment of the left part is in the sum. When a fragment is in both parts, instance search
finds it in the right one (`FragmentIn.right`, which it tries first), as it finds a component of
both factors of a product of ghost state in the right factor (`Component.right`). Fragments are
compared as terms, so two libraries whose fragments are equal share that slot: a library gives
its fragment an operation type of its own. -/
instance FragmentIn.left {F : Fragment.{x}} {S₁ S₂ : Signature.{x}} [h : FragmentIn F S₁] :
    FragmentIn F (S₁ ⊕ₛ S₂) :=
  ⟨.inl h.slot, h.eq_part⟩

/-- A fragment of the right part is in the sum. -/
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

/-- The algebras of the fragments of the part `P` at the whole signatures `S A`: an algebra at
each slot of `P`. The algebras of a level are a family of the whole node signature,
`Algebras S A B GF r S`. -/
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

/-- The algebra `alg` of the fragment `F` of the part `P` is the one of the family `algs` at the
slot of `F`: what `AlgebraIn` states of a level, stated of a family. -/
class AlgebraOf (algs : Algebras S A B GF r P) [h : FragmentIn F P]
    (alg : Algebra S A B GF r F) : Prop where
  /-- The algebra of the family at the slot of the fragment is `alg`. -/
  agrees : cast (congrArg (Algebra S A B GF r) h.eq_part) alg = algs h.slot

/-- The algebra of the part with one fragment is the algebra of the family. -/
instance AlgebraOf.single {alg : Algebra S A B GF r F} :
    AlgebraOf (Algebras.single alg) alg :=
  ⟨rfl⟩

/-- An algebra of the family of the left part is the algebra of the sum at its slot there. -/
instance AlgebraOf.left [FragmentIn F P₁] {algs₁ : Algebras S A B GF r P₁}
    {algs₂ : Algebras S A B GF r P₂} {alg : Algebra S A B GF r F} [h : AlgebraOf algs₁ alg] :
    AlgebraOf (algs₁.sum algs₂) alg :=
  ⟨h.agrees⟩

/-- An algebra of the family of the right part is the algebra of the sum at its slot there. -/
instance AlgebraOf.right [FragmentIn F P₂] {algs₁ : Algebras S A B GF r P₁}
    {algs₂ : Algebras S A B GF r P₂} {alg : Algebra S A B GF r F} [h : AlgebraOf algs₂ alg] :
    AlgebraOf (algs₁.sum algs₂) alg :=
  ⟨h.agrees⟩

/-- The ground level of a family of the whole node signature installs each algebra of the family:
the algebras of the level are the family, so `AlgebraIn` and `AlgebraOf` state the same. -/
instance Level.ground_algebraIn [FragmentIn F S] {algs : Algebras S A B GF r S}
    {alg : Algebra S A B GF r F} [h : AlgebraOf algs alg] : AlgebraIn (Level.ground algs) alg :=
  ⟨h.agrees⟩

end Algebras

/-! ## The validities of a part -/

section Validities
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}
  {P P₁ P₂ : Signature.{max u v}} {F : Fragment.{max u v}}

/-- The validities of the fragments of the part `P` at the level `L`: a validity at each slot of
`P`. The validities of a theory are a family of the whole ask signature, `Validities L A`. -/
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

/-- The validity `V` of the fragment `F` of the part `P` is the one of the family `vals` at the
slot of `F`: what `ValidityIn` states of a theory, stated of a family. -/
class ValidityOf (vals : Validities L P) [h : FragmentIn F P] (V : Validity L F) : Prop where
  /-- The validity of the family at the slot of the fragment is `V`. -/
  agrees : cast (congrArg (Validity L) h.eq_part) V = vals h.slot

/-- The validity of the part with one fragment is the validity of the family. -/
instance ValidityOf.single {V : Validity L F} : ValidityOf (Validities.single V) V :=
  ⟨rfl⟩

/-- A validity of the family of the left part is the validity of the sum at its slot there. -/
instance ValidityOf.left [FragmentIn F P₁] {vals₁ : Validities L P₁} {vals₂ : Validities L P₂}
    {V : Validity L F} [h : ValidityOf vals₁ V] : ValidityOf (vals₁.sum vals₂) V :=
  ⟨h.agrees⟩

/-- A validity of the family of the right part is the validity of the sum at its slot there. -/
instance ValidityOf.right [FragmentIn F P₂] {vals₁ : Validities L P₁} {vals₂ : Validities L P₂}
    {V : Validity L F} [h : ValidityOf vals₂ V] : ValidityOf (vals₁.sum vals₂) V :=
  ⟨h.agrees⟩

/-- The theory of a family of the whole ask signature installs each validity of the family: the
validities of the theory are the family, so `ValidityIn` and `ValidityOf` state the same. -/
instance Validities.theory_validityIn [FragmentIn F A] {vals : Validities L A} {V : Validity L F}
    [h : ValidityOf vals V] : ValidityIn vals.theory V :=
  ⟨h.agrees⟩

/-! ### Preserving fitting -/

/-- The validity `V` preserves fitting at `Rank.succ r` with every injection, as the validity of a
library does when its fitting does not depend on the slot that it is installed at. A class, so that
the fitting of a family is found. -/
class Validity.PreservesFitsAll (V : Validity L F) : Prop where
  /-- The validity preserves fitting with every injection. -/
  preservesFits : ∀ ι, V.PreservesFits ι

/-- Every validity of the family preserves fitting at `Rank.succ r` with every injection: with
the injection of its slot in the whole ask signature in particular, which a part does not know. -/
class Validities.PreservesFitsAll (vals : Validities L P) : Prop where
  /-- The validity at each slot preserves fitting with every injection. -/
  validity_preservesFitsAll : ∀ i, (vals i).PreservesFitsAll

/-- The family of one validity that preserves fitting with every injection. -/
instance Validities.PreservesFitsAll.single {V : Validity L F} [h : V.PreservesFitsAll] :
    (Validities.single V).PreservesFitsAll :=
  ⟨fun _ => h⟩

/-- The family of no validity. -/
instance Validities.PreservesFitsAll.none : (Validities.none (L := L)).PreservesFitsAll :=
  ⟨nofun⟩

/-- The family of a sum of parts, from the families of the parts. -/
instance Validities.PreservesFitsAll.sum {vals₁ : Validities L P₁} {vals₂ : Validities L P₂}
    [h₁ : vals₁.PreservesFitsAll] [h₂ : vals₂.PreservesFitsAll] :
    (vals₁.sum vals₂).PreservesFitsAll :=
  ⟨fun
    | .inl i => h₁.validity_preservesFitsAll i
    | .inr i => h₂.validity_preservesFitsAll i⟩

/-- The theory of a family whose validities preserve fitting preserves fitting: so instance search
finds that what it knows fits at `Rank.succ r` (`Theory.fits_known`), and that its interpretation
at what is known is stratified (`Theory.interp_known_stratified`). -/
instance Validities.theory_preservesFits {vals : Validities L A} [h : vals.PreservesFitsAll] :
    vals.theory.PreservesFits :=
  ⟨fun i => (h.validity_preservesFitsAll i).preservesFits _⟩

end Validities

/-! ## The families that the libraries declare

A library declares the algebra of its node fragment (`AlgebraFor`) or the validity of its ask
fragment (`ValidityFor`) once, at every signature and level where its statement holds. The
algebra and the validity are `outParam`s, so instance search writes the family of a signature
into the level and the theory as a term of sums (`AlgebrasFor`, `ValiditiesFor`), at which the
membership instances above find each algebra and each validity. A library whose validity depends
on more than the level, the calls against an ambient call specification, declares none. The
standard signatures of HeapLang (`heapSig`, `HeapLang/Sig/Standard.lean`) find the user's
algebras and validities by `AlgebrasFor` and `ValiditiesFor`, and so by these declarations. -/

section Declared
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {r : I} {S A P₁ P₂ : Signature.{max u v}} {F : Fragment.{max u v}}

/-- The library of the fragment `F` declares `alg` its algebra at the signatures `S A`. -/
class AlgebraFor (F : Fragment.{max u v}) (S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I)
    (alg : outParam (Algebra S A B GF r F)) : Prop

/-- The algebras of the part `P` at the signatures `S A` are the ones that the libraries of its
fragments declare. -/
class AlgebrasFor (P S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I)
    (algs : outParam (Algebras S A B GF r P)) : Prop

/-- The algebras of the part with one fragment: the algebra that its library declares. -/
instance AlgebrasFor.single {alg : Algebra S A B GF r F} [AlgebraFor F S A B GF r alg] :
    AlgebrasFor (Signature.single F) S A B GF r (.single alg) :=
  ⟨⟩

/-- The algebras of the part with no fragment. -/
instance AlgebrasFor.none : AlgebrasFor Signature.none S A B GF r .none :=
  ⟨⟩

/-- The algebras of a sum of parts: the sum of those of the parts. -/
instance AlgebrasFor.sum {algs₁ : Algebras S A B GF r P₁} {algs₂ : Algebras S A B GF r P₂}
    [AlgebrasFor P₁ S A B GF r algs₁] [AlgebrasFor P₂ S A B GF r algs₂] :
    AlgebrasFor (P₁ ⊕ₛ P₂) S A B GF r (algs₁.sum algs₂) :=
  ⟨⟩

/-- The library of the fragment `F` declares `V` its validity at the level `L`. -/
class ValidityFor (F : Fragment.{max u v}) (L : Level S A B GF r)
    (V : outParam (Validity L F)) : Prop

/-- The validities of the part `P` at the level `L` are the ones that the libraries of its
fragments declare. -/
class ValiditiesFor (P : Signature.{max u v}) (L : Level S A B GF r)
    (vals : outParam (Validities L P)) : Prop

/-- The validities of the part with one fragment: the validity that its library declares. -/
instance ValiditiesFor.single {L : Level S A B GF r} {V : Validity L F} [ValidityFor F L V] :
    ValiditiesFor (Signature.single F) L (.single V) :=
  ⟨⟩

/-- The validities of the part with no fragment. -/
instance ValiditiesFor.none {L : Level S A B GF r} : ValiditiesFor Signature.none L .none :=
  ⟨⟩

/-- The validities of a sum of parts: the sum of those of the parts. -/
instance ValiditiesFor.sum {L : Level S A B GF r} {vals₁ : Validities L P₁}
    {vals₂ : Validities L P₂} [ValiditiesFor P₁ L vals₁] [ValiditiesFor P₂ L vals₂] :
    ValiditiesFor (P₁ ⊕ₛ P₂) L (vals₁.sum vals₂) :=
  ⟨⟩

/-- The ground level whose algebras are the ones that the libraries of the fragments of `S`
declare, found by instance search. -/
abbrev Level.declared (S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I)
    {algs : Algebras S A B GF r S} [AlgebrasFor S S A B GF r algs] : Level S A B GF r :=
  Level.ground algs

/-- The theory whose validities are the ones that the libraries of the fragments of `A` declare,
found by instance search. -/
abbrev Theory.declared (L : Level S A B GF r) {vals : Validities L A} [ValiditiesFor A L vals] :
    Theory L :=
  vals.theory

end Declared

end Formula
end NoStepIndex

end
