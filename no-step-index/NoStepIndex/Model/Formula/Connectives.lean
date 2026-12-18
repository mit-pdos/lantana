module

public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.Model.Formula.Sum

/-! # The connectives: a fragment over type codes

The connectives of the logic are one fragment of the formula language (`connectives El`), over
type codes: a type `TyCode` of type codes and their elements `El X t` at a carrier `X`. Its
operations (`Connective`) are a pure proposition, the separating conjunction, the wand, the
disjunction, the intuitionistic modality `□`, and the two quantifiers over the elements of a type
code; a type code may decode to the carrier, so a formula may quantify over the propositions of the
rank. Its algebra reads each connective as itself (`connectivesAlgebra`), and the library declares
it (`connectives_algebraFor`, `Model/Formula/Sum.lean`). Where the connectives are installed
(`Connectives`, one line at a level built from a family of algebras), each is a reducible
constructor of codes whose meaning is stated as the connective of the meanings; finite separating
conjunctions are derived (`Code.bigSepL`). A
fragment for clients: no theorem of the core rests on it. See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v x

/-! ## The fragment of the connectives -/

/-- The two positions of a binary connective. -/
inductive Side : Type x where
  /-- The left operand. -/
  | left
  /-- The right operand. -/
  | right

/-- The connectives, over the type codes `TyCode`. -/
inductive Connective (TyCode : Type x) : Type x where
  /-- A pure proposition. -/
  | protected pure (φ : Prop)
  /-- The separating conjunction. -/
  | sep
  /-- The magic wand. -/
  | wand
  /-- The disjunction. -/
  | protected or
  /-- The intuitionistic modality `□`. -/
  | box
  /-- The universal quantifier over the elements of the type code `t`. -/
  | «forall» (t : TyCode)
  /-- The existential quantifier over the elements of the type code `t`. -/
  | «exists» (t : TyCode)

/-- The positions of the children of a connective at the carrier `X`: none for a pure proposition,
two for a binary connective, one for the modality, and the elements `El X t` for a quantifier over
`t`. -/
def Connective.Pos {TyCode : Type x} (El : Type x → TyCode → Type x) :
    Connective TyCode → Type x → Type x
  | .pure _, _ => PEmpty
  | .sep, _ => Side
  | .wand, _ => Side
  | .or, _ => Side
  | .box, _ => PUnit
  | .«forall» t, X => El X t
  | .«exists» t, X => El X t

/-- The fragment of the connectives over the type codes `TyCode`, whose elements at a carrier are
given by `El`. -/
abbrev connectives {TyCode : Type x} (El : Type x → TyCode → Type x) : Fragment.{x} :=
  ⟨Connective TyCode, Connective.Pos El⟩

section Connectives
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}
variable {TyCode : Type (max u v)} (El : Type (max u v) → TyCode → Type (max u v))

/-- The algebra of the connectives at the rank `r`: each connective is itself on the meanings of the
children. -/
def connectivesAlgebra : Algebra S A B GF r (connectives.{max u v} El) where
  eval o _ vs := match o with
    | .pure φ => iprop(⌜φ⌝)
    | .sep => iprop(vs .left ∗ vs .right)
    | .wand => iprop(vs .left -∗ vs .right)
    | .or => iprop(vs .left ∨ vs .right)
    | .box => iprop(□ vs ⟨⟩)
    | .«forall» _ => iprop(∀ x, vs x)
    | .«exists» _ => iprop(∃ x, vs x)
  fits o _ vs h := by
    cases o with
    | pure φ => exact fits_pure _ φ
    | sep => exact (h .left).sep (h .right)
    | wand => exact (h .left).wand (h .right)
    | or => exact (h .left).or (h .right)
    | box => exact (h ⟨⟩).intuitionistically
    | «forall» t => exact Fits.forall h
    | «exists» t => exact Fits.exists h

/-- The connectives are installed at the level `L`: `connectives El` is in the signature, with
`connectivesAlgebra`. The type codes are found from the level. So no instance gives the class from
the membership of the algebra, which would ask `FragmentIn (connectives El) S` with `El` unknown,
and a level built from a family of algebras installs the connectives in one line, where instance
search finds the rest: `instance : Connectives L El := ⟨inferInstance⟩`. -/
class Connectives (L : Level S A B GF r) {TyCode : outParam (Type (max u v))}
    (El : outParam (Type (max u v) → TyCode → Type (max u v)))
    extends FragmentIn (connectives.{max u v} El) S where
  /-- The algebra of the connectives is installed at the level. -/
  installed : AlgebraIn L (connectivesAlgebra El)

attribute [instance] Connectives.installed

variable {El} in
/-- The library of the connectives declares their algebra, at every pair of signatures. -/
instance connectives_algebraFor : AlgebraFor (connectives.{max u v} El) S A B GF r
    (connectivesAlgebra El) :=
  ⟨⟩

/-! ## The constructors -/

variable {El} {L : Level S A B GF r} [Connectives L El]

open Formula.Notation

namespace Code

/-- A pure proposition. -/
protected abbrev pure (φ : Prop) : Code L :=
  (node (L := L) (connectivesAlgebra El) (.pure φ) nofun).stated fun _ => iprop(⌜φ⌝)

/-- The separating conjunction. -/
abbrev sep (p q : Code L) : Code L :=
  (node (L := L) (connectivesAlgebra El) .sep fun | .left => p | .right => q).stated
    fun G => iprop(p.pred G ∗ q.pred G)

/-- The magic wand. -/
abbrev wand (p q : Code L) : Code L :=
  (node (L := L) (connectivesAlgebra El) .wand fun | .left => p | .right => q).stated
    fun G => iprop(p.pred G -∗ q.pred G)

/-- The disjunction. -/
protected abbrev or (p q : Code L) : Code L :=
  (node (L := L) (connectivesAlgebra El) .or fun | .left => p | .right => q).stated
    fun G => iprop(p.pred G ∨ q.pred G)

/-- The intuitionistic modality `□`. -/
abbrev box (p : Code L) : Code L :=
  (node (L := L) (connectivesAlgebra El) .box fun _ => p).stated fun G => iprop(□ p.pred G)

/-- The universal quantifier over the elements of the type code `t`. -/
abbrev «forall» (t : TyCode) (p : El (Carrier B GF r) t → Code L) : Code L :=
  (node (L := L) (connectivesAlgebra El) (.«forall» t) p).stated fun G => iprop(∀ x, (p x).pred G)

/-- The existential quantifier over the elements of the type code `t`. -/
abbrev «exists» (t : TyCode) (p : El (Carrier B GF r) t → Code L) : Code L :=
  (node (L := L) (connectivesAlgebra El) (.«exists» t) p).stated fun G => iprop(∃ x, (p x).pred G)

/-! ## Derived codes -/

/-- Finite separating conjunctions, derived: the formula ends in the native leaf `emp`, and the
meaning is stated as the big separating conjunction of the logic. -/
abbrev bigSepL {α : Type _} (p : α → Code L) (xs : List α) : Code L :=
  (xs.foldr (fun x q => (p x).sep q) (native iprop(emp) (fits_emp r))).stated
    (fun G => iprop([∗list] x ∈ xs, (p x).pred G)) <| funext fun G => by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (fun P => iprop((p x).pred G ∗ P)) ih

end Code

end Connectives

end Formula
end NoStepIndex

end
