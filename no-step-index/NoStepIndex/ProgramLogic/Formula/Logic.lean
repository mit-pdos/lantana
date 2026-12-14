import NoStepIndex.ProgramLogic.Formula.Code

/-! # The connectives: a fragment over binder codes

The connectives of the logic are one fragment of the formula language
(`NoStepIndex/ProgramLogic/Formula/Formula.lean`), over binder codes: a type `Code` of codes and
their elements `El X t` at a carrier `X`. Its operations (`Connective`) are a pure fact, the
separating conjunction, the wand, the disjunction, the persistence modality, and the two
quantifiers over the elements of a binder code; the positions of a quantifier over `t` are the
elements `El X t`, so a code may decode to the carrier itself and a formula may quantify over the
propositions of the rank stored natively. The fragment is `logic El`, and its algebra
`logicAlgebra` reads each connective as itself, from the meanings of the children. The
connectives are installed at a level (`Connectives L El`) when the fragment is in its signature
and `logicAlgebra` is its algebra there; the binder codes are found from the level.

At a level where the connectives are installed, each connective is a constructor of codes
(`NoStepIndex/ProgramLogic/Formula/Code.lean`), a node whose meaning is the connective of the
meanings, by computation: `(p.sep q).pred G` is `p.pred G ∗ q.pred G` by `rfl`, and so for the
others (`Encoded.sep_pred`, …, stated for `simp`). The derived codes are generic: finite
separating conjunctions (`Encoded.bigSep`), a postcondition that returns a resource and another
claim (`Encoded.nested`), a family of guarded claims whose argument is chosen at the call
(`Encoded.lateChoice`), and a cell that holds a value next to a persistent family of claims about
it (`Encoded.cell`).

| Statement | Here |
|---|---|
| the connectives and their positions | `Connective`, `Connective.Pos`, `Side` |
| the fragment of the connectives, its algebra | `logic`, `logicAlgebra` |
| the connectives installed at a level | `Connectives` |
| a fact | `Encoded.fact` |
| the connectives | `Encoded.sep`, `Encoded.wand`, `Encoded.disj`, `Encoded.box` |
| the quantifiers over the elements of a binder code | `Encoded.forall`, `Encoded.exists` |
| their meanings, by computation | `Encoded.fact_pred`, `Encoded.sep_pred`, … |
| finite separating conjunctions | `Encoded.bigSep`, `Encoded.bigSep_pred` |
| a resource and a claim returned | `Encoded.nested` |
| guarded claims chosen at the call, a cell of claims | `Encoded.lateChoice`, `Encoded.cell` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l x

/-! ## The fragment of the connectives -/

/-- The two positions of a binary connective. -/
inductive Side : Type x where
  /-- The left operand. -/
  | left
  /-- The right operand. -/
  | right

/-- The connectives, over the binder codes `Code`. -/
inductive Connective (Code : Type x) : Type x where
  /-- A pure fact. -/
  | fact (φ : Prop)
  /-- The separating conjunction. -/
  | sep
  /-- The magic wand. -/
  | wand
  /-- The disjunction. -/
  | disj
  /-- The persistence modality. -/
  | box
  /-- The universal quantifier over the elements of the code `t`. -/
  | «forall» (t : Code)
  /-- The existential quantifier over the elements of the code `t`. -/
  | «exists» (t : Code)

/-- The positions of the children of a connective at the carrier `X`: none for a fact, two for a
binary connective, one for the modality, and the elements `El X t` for a quantifier over `t`. -/
def Connective.Pos {Code : Type x} (El : Type x → Code → Type x) :
    Connective Code → Type x → Type x
  | .fact _, _ => PEmpty
  | .sep, _ => Side
  | .wand, _ => Side
  | .disj, _ => Side
  | .box, _ => PUnit
  | .«forall» t, X => El X t
  | .«exists» t, X => El X t

/-- The fragment of the connectives over the binder codes `Code`, whose elements at a carrier are
given by `El`. -/
abbrev logic {Code : Type x} (El : Type x → Code → Type x) : Fragment.{x} :=
  ⟨Connective Code, Connective.Pos El⟩

section Logic
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}
variable {Code : Type (max u v l)} (El : Type (max u v l) → Code → Type (max u v l))

/-- **The algebra of the connectives** at the rank `r`: each connective is itself, on the
meanings of the children; the formulas of the children are not used. -/
def logicAlgebra : Algebra Mask Expr Val S B GF r (logic.{max u v l} El) where
  run o _ vs := match o with
    | .fact φ => iprop(⌜φ⌝)
    | .sep => iprop(vs .left ∗ vs .right)
    | .wand => iprop(vs .left -∗ vs .right)
    | .disj => iprop(vs .left ∨ vs .right)
    | .box => iprop(□ vs ⟨⟩)
    | .«forall» _ => iprop(∀ x, vs x)
    | .«exists» _ => iprop(∃ x, vs x)
  fits o _ vs h := by
    cases o with
    | fact φ => exact fits_pure _ φ
    | sep => exact (h .left).sep (h .right)
    | wand => exact (h .left).wand (h .right)
    | disj => exact (h .left).or (h .right)
    | box => exact (h ⟨⟩).intuitionistically
    | «forall» t => exact Fits.forall h
    | «exists» t => exact Fits.exists h

/-- **The connectives are installed at the level `L`**, over the binder codes whose elements are
given by `El`: the fragment `logic El` is in the signature, and `logicAlgebra` is its algebra at
`L`. The binder codes are found from the level. -/
class Connectives (L : Level Mask Expr Val S B GF r) {Code : outParam (Type (max u v l))}
    (El : outParam (Type (max u v l) → Code → Type (max u v l)))
    extends FragmentIn (logic.{max u v l} El) S where
  /-- The algebra of the connectives is installed at the level. -/
  installed : AlgebraIn L (logicAlgebra (Mask := Mask) (Expr := Expr) (Val := Val) (B := B)
    (GF := GF) (r := r) (S := S) El)

attribute [instance] Connectives.installed

/-! ## The constructors -/

variable {El} {L : Level Mask Expr Val S B GF r} [InvIn GF (Form Mask Expr Val S)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [Connectives L El]

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF

namespace Encoded

/-- A pure fact. -/
def fact (φ : Prop) : Encoded L :=
  node (logicAlgebra El) (.fact φ) nofun

/-- The separating conjunction. -/
def sep (p q : Encoded L) : Encoded L :=
  node (logicAlgebra El) .sep fun | .left => p | .right => q

/-- The magic wand. -/
def wand (p q : Encoded L) : Encoded L :=
  node (logicAlgebra El) .wand fun | .left => p | .right => q

/-- The disjunction. -/
def disj (p q : Encoded L) : Encoded L :=
  node (logicAlgebra El) .disj fun | .left => p | .right => q

/-- The persistence modality. -/
def box (p : Encoded L) : Encoded L :=
  node (logicAlgebra El) .box fun _ => p

/-- The universal quantifier over the elements of the binder code `t`. -/
def «forall» (t : Code) (p : El (Carrier B GF r) t → Encoded L) : Encoded L :=
  node (logicAlgebra El) (.«forall» t) p

/-- The existential quantifier over the elements of the binder code `t`. -/
def «exists» (t : Code) (p : El (Carrier B GF r) t → Encoded L) : Encoded L :=
  node (logicAlgebra El) (.«exists» t) p

/-- The meaning of a fact. -/
@[simp] theorem fact_pred (φ : Prop) (G : Know) : (fact (L := L) φ).pred G = iprop(⌜φ⌝) :=
  rfl

/-- The meaning of a separating conjunction. -/
@[simp] theorem sep_pred (p q : Encoded L) (G : Know) :
    (p.sep q).pred G = iprop(p.pred G ∗ q.pred G) :=
  rfl

/-- The meaning of a wand. -/
@[simp] theorem wand_pred (p q : Encoded L) (G : Know) :
    (p.wand q).pred G = iprop(p.pred G -∗ q.pred G) :=
  rfl

/-- The meaning of a disjunction. -/
@[simp] theorem disj_pred (p q : Encoded L) (G : Know) :
    (p.disj q).pred G = iprop(p.pred G ∨ q.pred G) :=
  rfl

/-- The meaning of the persistence modality. -/
@[simp] theorem box_pred (p : Encoded L) (G : Know) : p.box.pred G = iprop(□ p.pred G) :=
  rfl

/-- The meaning of a universal quantifier. -/
@[simp] theorem forall_pred (t : Code) (p : El (Carrier B GF r) t → Encoded L) (G : Know) :
    («forall» t p).pred G = iprop(∀ x, (p x).pred G) :=
  rfl

/-- The meaning of an existential quantifier. -/
@[simp] theorem exists_pred (t : Code) (p : El (Carrier B GF r) t → Encoded L) (G : Know) :
    («exists» t p).pred G = iprop(∃ x, (p x).pred G) :=
  rfl

/-! ## Derived codes -/

/-- **Finite separating conjunctions**, derived: no operation is added. -/
def bigSep {α : Type _} (p : α → Encoded L) : List α → Encoded L
  | [] => native iprop(emp) (fits_emp r)
  | x :: xs => (p x).sep (bigSep p xs)

/-- The meaning of a finite separating conjunction. -/
@[simp] theorem bigSep_pred {α : Type _} (p : α → Encoded L) (xs : List α) (G : Know) :
    (bigSep p xs).pred G = iprop([∗list] x ∈ xs, (p x).pred G) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun P => iprop((p x).pred G ∗ P)) ih

section Call
variable {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)]

set_option hygiene false in
/-- The claims of the rank `r`. -/
local notation "Cl" => Claim Mask Expr Val S (Carrier B GF r)

/-- **A resource and a claim returned.** The claim whose postcondition is a native resource `R v`
next to the claim `c v` runs with the postcondition `R v` next to the known claim `c v`. -/
theorem nested (E : Mask) (e : Expr) (c : Val → Cl) (R : Val → IProp I B GF)
    (hR : ∀ v, Fits r (R v)) :
    L.known (claim E e fun v => (native (L := L) (R v) (hR v)).sep (call (c v))) ⊢
      L.wp E e (fun v => iprop(R v ∗ L.known (c v))) :=
  execute E e fun v => (native (R v) (hR v)).sep (call (c v))

/-- **Guarded claims chosen at the call**: for every element `x` of the code `t`, the native
precondition `R x` gives the claim `c x`. The argument is chosen when the claim is used. -/
def lateChoice (t : Code) (R : El (Carrier B GF r) t → IProp I B GF) (hR : ∀ x, Fits r (R x))
    (c : El (Carrier B GF r) t → Cl) : Encoded L :=
  «forall» t fun x => (native (R x) (hR x)).wand (call (c x))

/-- The meaning of guarded claims chosen at the call. -/
@[simp] theorem lateChoice_pred (t : Code) (R : El (Carrier B GF r) t → IProp I B GF)
    (hR : ∀ x, Fits r (R x)) (c : El (Carrier B GF r) t → Cl) (G : Know) :
    (lateChoice (L := L) t R hR c).pred G = iprop(∀ x, R x -∗ G (c x)) :=
  rfl

/-- **A cell of claims**: some element `f` of the code `t` with the native resource `R f`, next to
the persistent family of the claims `c f m` over the elements `m` of the code `n`. -/
def cell (t n : Code) (R : El (Carrier B GF r) t → IProp I B GF) (hR : ∀ f, Fits r (R f))
    (c : El (Carrier B GF r) t → El (Carrier B GF r) n → Cl) : Encoded L :=
  «exists» t fun f => (native (R f) (hR f)).sep («forall» n fun m => call (c f m)).box

/-- The meaning of a cell of claims. -/
@[simp] theorem cell_pred (t n : Code) (R : El (Carrier B GF r) t → IProp I B GF)
    (hR : ∀ f, Fits r (R f)) (c : El (Carrier B GF r) t → El (Carrier B GF r) n → Cl)
    (G : Know) :
    (cell (L := L) t n R hR c).pred G = iprop(∃ f, R f ∗ □ (∀ m, G (c f m))) :=
  rfl

end Call

end Encoded

end Logic

end Formula
end NoStepIndex

end
