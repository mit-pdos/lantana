module

public import NoStepIndex.Examples.ProgramLogic.Formula.Client
public import NoStepIndex.Examples.ProgramLogic.Formula.World

/-! # Linking the client at a second assembly

The callback of `Examples/ProgramLogic/Formula/Client.lean`, proved once at an abstract
signature, linked at the world of the examples and at an assembly its author did not know
(`docs/two-foundations.md` §5, "What a user gets"): a signature of three fragments, one of them,
the conjunction, defined here by a third party, with binder codes extended by a type constructor
`Option` of that party. Linking is instantiation: a library states the fragments it needs by
their installation classes and reasons by the local reduction law, so the same closed statement
holds at both assemblies (`exchange_safe`, `safety`); nothing relates the two worlds. The
constructor `Encoded.and` and its two lemmas are declared in the namespace of the codes, for dot
notation: this file is the one example that declares into a namespace of the theory, as the
pattern for a fragment of a third party.

Main statements: `exchange_safe`, `safety`, `read_handleAndClaim`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open Ordinals

universe u v l x

/-! ## The conjunction, a fragment of a third party -/

namespace Formula.Link

/-- The fragment of the conjunction: one operation, with two children. -/
abbrev conjunction : Fragment.{x} := ⟨PUnit, fun _ _ => Side⟩

section Conjunction
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

/-- The algebra of the conjunction at the rank `r`: the conjunction of the meanings of the two
children. -/
def conjunctionAlgebra : Algebra Mask Expr Val S B GF r conjunction.{max u v l} where
  run _ _ vs := iprop(vs .left ∧ vs .right)
  fits _ _ _ h := (h .left).and (h .right)

/-- The conjunction is installed at the level `L`. -/
class Conjunction (L : Level Mask Expr Val S B GF r)
    extends FragmentIn conjunction.{max u v l} S where
  /-- The algebra of the conjunction is installed at the level. -/
  installed : AlgebraIn L (conjunctionAlgebra (Mask := Mask) (Expr := Expr) (Val := Val)
    (B := B) (GF := GF) (r := r) (S := S))

attribute [instance] Conjunction.installed

end Conjunction

end Formula.Link

namespace Formula.Encoded
open Formula.Link

variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I} {L : Level Mask Expr Val S B GF r} [Conjunction L]

open Formula.Notation

/-- The conjunction of two codes: the node of the conjunction over them. -/
def and (p q : Encoded L) : Encoded L :=
  node conjunctionAlgebra ⟨⟩ fun | .left => p | .right => q

@[simp] theorem and_pred (p q : Encoded L) (G : Know) :
    (p.and q).pred G = iprop(p.pred G ∧ q.pred G) :=
  rfl

/-- The reading of a conjunction at every knowledge is the conjunction of the readings of its
children. -/
theorem read_and (p q : Encoded L) (G : Know) :
    L.eval G (p.and q).form = iprop(L.eval G p.form ∧ L.eval G q.form) := by
  rw [(p.and q).read G, p.read G, q.read G]
  rfl

end Formula.Encoded

/-! ## The second assembly -/

namespace Formula.Link

/-- The type constructors of the assembly: one unary constructor, `Option`, on any code. -/
def optionOps : TyOps.{0} where
  Tag := PUnit
  Arg _ := PUnit
  act _ args _ := Option (args ⟨⟩)

/-- `Option` of a binder code. -/
abbrev option (a : Ty optionOps) : Ty optionOps := .ext ⟨⟩ fun _ => a

/-- The masks: the sets of names below the rank `1`. -/
abbrev Mask : Type 1 := MaskAt (0 : Ordinal.{0})

/-- The elements of the binder codes, with the type constructor `Option`. -/
abbrev El : Type 1 → Ty optionOps → Type 1 := Ty.El

/-- The slots of the signature. -/
inductive Slot : Type where
  /-- The connectives. -/
  | connectives
  /-- The handles of invariants. -/
  | handles
  /-- The conjunction. -/
  | conjunction

/-- The fragments of the assembly: the connectives over `Ty optionOps`, the handles of
invariants, and the conjunction. -/
def parts : Slot → Fragment.{1}
  | .connectives => logic El
  | .handles => handles
  | .conjunction => conjunction

/-- The signature of the assembly. -/
abbrev sig : Signature.{1} := ⟨Slot, parts⟩

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The ghost state: invariants whose labels are the formulas of the signature. -/
abbrev GF : Type 1 → Type 1 := Over (Form Mask Exp Val sig) RegF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The knowledges. -/
abbrev Know : Type 1 := Claim Mask Exp Val sig Raw → IProp Ordinal.{0} Base GF

/-- The connectives are the fragment at the slot `connectives`. -/
instance instFragmentInLogic : FragmentIn (logic El) sig := ⟨.connectives, rfl⟩

/-- The handles are the fragment at the slot `handles`. -/
instance instFragmentInHandles : FragmentIn handles sig := ⟨.handles, rfl⟩

/-- The conjunction is the fragment at the slot `conjunction`. -/
instance instFragmentInConjunction : FragmentIn conjunction sig := ⟨.conjunction, rfl⟩

/-- The algebras of the rank `0`: the connectives, the handles and the conjunction. -/
def algebras : (i : Slot) → Algebra Mask Exp Val sig Base GF (0 : Ordinal.{0}) (sig.part i)
  | .connectives => logicAlgebra El
  | .handles => handlesAlgebra
  | .conjunction => conjunctionAlgebra

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level Mask Exp Val sig Base GF (0 : Ordinal.{0}) := Level.ground algebras

/-- The connectives are installed at the level, over the binder codes `Ty optionOps`. -/
instance instConnectivesLevel : Connectives level El :=
  { instFragmentInLogic with installed := ⟨rfl⟩ }

/-- The handles are installed at the level. -/
instance instHandlesLevel : Handles level := { instFragmentInHandles with installed := ⟨rfl⟩ }

/-- The conjunction is installed at the level. -/
instance instConjunctionLevel : Conjunction level :=
  { instFragmentInConjunction with installed := ⟨rfl⟩ }

/-! ## The client at the world of the examples and at this assembly -/

section Client
open Language.Notation PrimStep
open Iris.HeapLang (State)
open HeapLangNotation
open Foundations.Callback (exchange demo)

/-- The cell of tasks at the world of the examples: `l` holds a value with the persistent claim
of a task about it. -/
abbrev taskCell (l : Loc) : Encoded World.level :=
  World.makeCell l Unit fun f _ => World.task f hl_val(#())

theorem exchange_known (l : Loc) :
    (taskCell l).handle NSet.univ ⊢ World.known (World.task (exchange l) hl_val(#())) :=
  Client.exchange_known World.level World.full rfl l

/-- The client at the world of the examples is safe from the empty heap. -/
theorem exchange_safe (es : List Exp) (σ : State)
    (hsteps : ([demo], (default : State)) -·->ₜₚ* (es, σ)) : ∀ e ∈ es, NotStuck (e, σ) :=
  Client.exchange_safe World.level World.full rfl es σ hsteps

/-- The client at this assembly is safe from the empty heap. -/
theorem safety : Client.Safe :=
  Client.exchange_safe level (MaskAt.full 0) rfl

end Client

/-! ## The codes of the assembly -/

/-- The meaning of an existential quantifier over `List (Option Raw)`: the type constructor of the
assembly inside a built-in one, around the carrier. -/
example (p : List (Option Raw) → Encoded level) (G : Know) :
    (Encoded.exists (L := level) (Ty.list (option .lower)) p).pred G =
      iprop(∃ xs : List (Option Raw), (p xs).pred G) :=
  rfl

/-- The meaning of a universal quantifier over `Option (Raw → Raw)`: the type constructor of the
assembly outside a built-in one. -/
example (p : Option (Raw → Raw) → Encoded level) (G : Know) :
    (Encoded.forall (L := level) (option (.arr .lower .lower)) p).pred G =
      iprop(∀ f : Option (Raw → Raw), (p f).pred G) :=
  rfl

/-- The meaning of an existential quantifier over the types of data themselves. -/
example (p : Type → Encoded level) (G : Know) :
    (Encoded.exists (L := level) Ty.types p).pred G = iprop(∃ V : Type, (p V).pred G) :=
  rfl

/-- A code of the three fragments: the handle of the code `p` in the namespace `N`, and the claim
`c` next to the fact `φ`, under the conjunction. -/
def handleAndClaim (p : Encoded level) (N : Name → Prop) (c : Claim Mask Exp Val sig Raw)
    (φ : Prop) : Encoded level :=
  (p.inv N).and ((Encoded.call c).sep (Encoded.fact φ))

/-- The code of the three fragments reads at every knowledge as its meaning. -/
theorem read_handleAndClaim (p : Encoded level) (N : Name → Prop)
    (c : Claim Mask Exp Val sig Raw) (φ : Prop) (G : Know) :
    level.eval G (handleAndClaim p N c φ).form = iprop(p.handle N ∧ (G c ∗ ⌜φ⌝)) :=
  (handleAndClaim p N c φ).read G

end Formula.Link
end NoStepIndex

end

end
