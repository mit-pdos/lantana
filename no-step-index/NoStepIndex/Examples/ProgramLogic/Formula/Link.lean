import NoStepIndex.Examples.ProgramLogic.Formula.Client
import NoStepIndex.Examples.ProgramLogic.Formula.World

/-! # Linking the client at a second assembly

The callback of `Examples/ProgramLogic/Formula/Client.lean`, proved once at an abstract
signature, linked at the world of the examples and at an assembly its author did not know
(`docs/two-foundations.md` §5, "What a user gets"): a signature of three fragments, one of them,
the conjunction, defined here by a third party, with binder codes extended by a type constructor
`Option` of that party, and the calls as the one ask. Linking is instantiation: a library states
the fragments and judgments it needs by their installation classes and reasons by their rules, so
the same closed statement holds at both assemblies (`exchange_safe`, `safety`); nothing relates
the two worlds. The
constructor `Encoded.and` and its two lemmas are declared in the namespace of the codes, for dot
notation: this file is the one example that declares into a namespace of the theory, as the
pattern for a fragment of a third party.

Main statements: `exchange_safe`, `safety`, `read_handleAndClaim`. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open Ordinals

universe u v x

/-! ## The conjunction, a fragment of a third party -/

namespace Formula.Link

/-- The fragment of the conjunction: one operation, with two children. -/
abbrev conjunction : Fragment.{x} := ⟨PUnit, fun _ _ => Side⟩

section Conjunction
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

/-- The algebra of the conjunction at the rank `r`: the conjunction of the meanings of the two
children. -/
def conjunctionAlgebra : Algebra S A B GF r conjunction.{max u v} where
  run _ _ vs := iprop(vs .left ∧ vs .right)
  fits _ _ _ h := (h .left).and (h .right)

/-- The conjunction is installed at the level `L`. -/
class Conjunction (L : Level S A B GF r) extends FragmentIn conjunction.{max u v} S where
  /-- The algebra of the conjunction is installed at the level. -/
  installed : AlgebraIn L (conjunctionAlgebra (A := A) (B := B) (GF := GF) (r := r) (S := S))

attribute [instance] Conjunction.installed

end Conjunction

end Formula.Link

namespace Formula.Encoded
open Formula.Link

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}
  [Conjunction L]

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

/-- The node signature of the assembly. -/
abbrev sig : Signature.{1} := ⟨Slot, parts⟩

/-- The ask signature of the assembly: the calls alone. -/
abbrev asks : Signature.{1} := callsOnly Mask Exp Val

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The ghost state: invariants whose labels are the formulas of the signature. -/
abbrev GF : Type 1 → Type 1 := Over (Form sig asks) RegF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The knowledges. -/
abbrev Know : Type 1 := Claim sig asks Raw → IProp Ordinal.{0} Base GF

/-- The connectives are the fragment at the slot `connectives`. -/
instance instFragmentInLogic : FragmentIn (logic El) sig := ⟨.connectives, rfl⟩

/-- The handles are the fragment at the slot `handles`. -/
instance instFragmentInHandles : FragmentIn handles sig := ⟨.handles, rfl⟩

/-- The conjunction is the fragment at the slot `conjunction`. -/
instance instFragmentInConjunction : FragmentIn conjunction sig := ⟨.conjunction, rfl⟩

/-- The algebras of the rank `0`: the connectives, the handles and the conjunction. -/
def algebras : (i : Slot) → Algebra sig asks Base GF (0 : Ordinal.{0}) (sig.part i)
  | .connectives => logicAlgebra El
  | .handles => handlesAlgebra
  | .conjunction => conjunctionAlgebra

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level sig asks Base GF (0 : Ordinal.{0}) := Level.ground algebras

/-- The connectives are installed at the level, over the binder codes `Ty optionOps`. -/
instance instConnectivesLevel : Connectives level El :=
  { instFragmentInLogic with installed := ⟨rfl⟩ }

/-- The handles are installed at the level. -/
instance instHandlesLevel : Handles level := { instFragmentInHandles with installed := ⟨rfl⟩ }

/-- The conjunction is installed at the level. -/
instance instConjunctionLevel : Conjunction level :=
  { instFragmentInConjunction with installed := ⟨rfl⟩ }

/-- The theory: the calls alone, against the empty ambient call specification. -/
abbrev theory : Theory level := callsTheory level (MaskMap.ground 0) ∅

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
    (taskCell l).handle NSet.univ ⊢
      World.known (Claim.inject (World.task (exchange l) hl_val(#()))) :=
  Client.exchange_known World.level World.full World.theory World.masks rfl l

/-- The client at the world of the examples is safe from the empty heap. -/
theorem exchange_safe (es : List Exp) (σ : State)
    (hsteps : ([demo], (default : State)) -·->ₜₚ* (es, σ)) : ∀ e ∈ es, NotStuck (e, σ) :=
  Client.exchange_safe World.level World.full World.theory World.masks rfl es σ hsteps

/-- The client at this assembly is safe from the empty heap. -/
theorem safety : Client.Safe :=
  Client.exchange_safe level (MaskAt.full 0) theory (MaskMap.ground 0) rfl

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

/-- A code of the three fragments and the ask: the handle of the code `p` in the namespace `N`,
and the call claim `c` next to the fact `φ`, under the conjunction. -/
def handleAndClaim (p : Encoded level) (N : Name → Prop)
    (c : Args (calls Mask Exp Val) Raw (Form sig asks Raw)) (φ : Prop) : Encoded level :=
  (p.inv N).and ((Encoded.call c).sep (Encoded.fact φ))

/-- The code of the three fragments reads at every knowledge as its meaning. -/
theorem read_handleAndClaim (p : Encoded level) (N : Name → Prop)
    (c : Args (calls Mask Exp Val) Raw (Form sig asks Raw)) (φ : Prop) (G : Know) :
    level.eval G (handleAndClaim p N c φ).form =
      iprop(p.handle N ∧ (G (Claim.inject c) ∗ ⌜φ⌝)) :=
  (handleAndClaim p N c φ).read G

end Formula.Link
end NoStepIndex

end
