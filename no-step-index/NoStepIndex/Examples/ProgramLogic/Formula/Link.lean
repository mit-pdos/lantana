module

public import NoStepIndex.Examples.ProgramLogic.Formula.Client
public import NoStepIndex.Examples.ProgramLogic.Formula.World

/-! # Linking the client at a second world

The callback of `Examples/ProgramLogic/Formula/Client.lean`, proved once at an abstract
signature, linked at the world of the examples and at a world its author did not know
(`docs/two-foundations.md` §5, "What a user gets"): a signature of three fragments, one of them,
the conjunction, defined here by a third party, with type codes extended by a type constructor
`Option` of that party, and the calls as the one ask. Linking is instantiation: a library states
the fragments and validities it needs by their installation classes and reasons by their rules,
so the same closed statement holds at both worlds (`exchange_safe`); nothing relates the two
worlds. The constructor `Code.and` and its lemma `Code.read_and` are declared in the namespace of
the codes, for dot notation: besides the instances at the naturals
(`Examples/Model/Ranks/Naturals.lean`), this file is the one example that declares into a
namespace of the core, as the pattern for a fragment of a third party.

Main statements: `exchange_safe`, `read_handleAndClaim`. -/

@[expose] public noncomputable section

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
  eval _ _ vs := iprop(vs .left ∧ vs .right)
  fits _ _ _ h := (h .left).and (h .right)

/-- The conjunction is installed at the level `L`. -/
class Conjunction (L : Level S A B GF r) [FragmentIn conjunction.{max u v} S] : Prop where
  /-- The algebra of the conjunction is installed at the level. -/
  installed : AlgebraIn L conjunctionAlgebra

attribute [instance] Conjunction.installed

end Conjunction

end Formula.Link

namespace Formula.Code
open Formula.Link

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}
  [FragmentIn conjunction.{max u v} S] [Conjunction L]

open Formula.Notation

/-- The conjunction of two codes: the node of the conjunction over them. -/
abbrev and (p q : Code L) : Code L :=
  node conjunctionAlgebra ⟨⟩ fun | .left => p | .right => q

/-- The reading of a conjunction at every knowledge is the conjunction of the readings of its
children. -/
theorem read_and (p q : Code L) (G : Know) :
    L.eval G (p.and q).form = iprop(L.eval G p.form ∧ L.eval G q.form) := by
  rw [(p.and q).read G, p.read G, q.read G]
  rfl

end Formula.Code

/-! ## The second world -/

namespace Formula.Link

/-- The type constructors of the world: one unary constructor, `Option`, on any code. -/
def optionOps : TyOps.{0} where
  Op := PUnit
  Pos _ := PUnit
  act _ args _ := Option (args ⟨⟩)

/-- `Option` of a type code. -/
abbrev option (a : Ty optionOps) : Ty optionOps := .app ⟨⟩ fun _ => a

/-- The masks: the sets of names below the rank `1`. -/
abbrev Mask : Type 1 := MaskAt (0 : Ordinal.{0})

/-- The elements of the type codes, with the type constructor `Option`. -/
abbrev El : Type 1 → Ty optionOps → Type 1 := Ty.El

/-- The slots of the node signature. -/
inductive NodeSlot : Type where
  /-- The connectives. -/
  | connectives
  /-- The handles of invariants. -/
  | handles
  /-- The conjunction. -/
  | conjunction

/-- The node fragments of the world: the connectives over `Ty optionOps`, the handles of
invariants, and the conjunction. -/
def nodeParts : NodeSlot → Fragment.{1}
  | .connectives => connectives El
  | .handles => handles
  | .conjunction => conjunction

/-- The node signature of the world. -/
abbrev nodes : Signature.{1} := ⟨NodeSlot, nodeParts⟩

/-- The ask signature of the world: the calls alone. -/
abbrev asks : Signature.{1} := callsOnly Mask Exp Val

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The ghost state: invariants whose labels are the formulas of the signature. -/
abbrev GF : Type 1 → Type 1 := Over (Form nodes asks) RegF

/-- The algebra of the base of this world; the type of every carrier mentions it. -/
scoped instance (priority := high) baseAlg : UCMRA Base := inferInstance

/-- The algebra of the ghost state of this world; the type of every carrier mentions it. -/
scoped instance (priority := high) ghostAlg (X : Type 1) : UCMRA (GF X) := inferInstance

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The local call claims. -/
abbrev CallClaim : Type 1 := Args (calls Mask Exp Val) Raw (Form nodes asks Raw)

/-- The knowledges. -/
abbrev Know : Type 1 := Claim nodes asks Raw → IProp Ordinal.{0} Base GF

/-- The connectives are the fragment at the slot `connectives`. -/
instance : FragmentIn (connectives El) nodes := ⟨.connectives, rfl⟩

/-- The handles are the fragment at the slot `handles`. -/
instance : FragmentIn handles nodes := ⟨.handles, rfl⟩

/-- The conjunction is the fragment at the slot `conjunction`. -/
instance : FragmentIn conjunction nodes := ⟨.conjunction, rfl⟩

/-- The algebras of the rank `0`: the connectives, the handles and the conjunction. -/
def algebras : (i : NodeSlot) → Algebra nodes asks Base GF (0 : Ordinal.{0}) (nodes.part i)
  | .connectives => connectivesAlgebra El
  | .handles => handlesAlgebra
  | .conjunction => conjunctionAlgebra

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level nodes asks Base GF (0 : Ordinal.{0}) := Level.ground algebras

/-- The connectives are installed at the level, over the type codes `Ty optionOps`. -/
instance : Connectives level El := ⟨⟨rfl⟩⟩

/-- The handles are installed at the level. -/
instance : Handles level := ⟨⟨rfl⟩⟩

/-- The conjunction is installed at the level. -/
instance : Conjunction level := ⟨⟨rfl⟩⟩

/-- The theory: the calls alone, against the empty ambient call specification. -/
abbrev theory : Theory level := callsTheory level (MaskMap.ground 0) ∅

/-! ## The client at the world of the examples and at this world -/

section Client
open HeapLangNotation
open Foundations.Callback (exchange)
open scoped Formula.World

/-- The cell of tasks at the world of the examples: `l` holds a value with the persistent claim
of a task about it. -/
abbrev taskCell (l : Loc) : Code World.level :=
  World.makeCell l Unit fun f _ => World.task f hl_val(#())

theorem exchange_known (l : Loc) :
    (taskCell l).handle NSet.univ ⊢
      World.known (World.task (exchange l) hl_val(#())) :=
  Client.exchange_known World.level World.full World.theory rfl l

/-- The client at the world of the examples is safe from the empty heap. -/
example : Client.Safe :=
  Client.exchange_safe World.level World.full World.theory rfl

/-- The client at this world is safe from the empty heap. -/
theorem exchange_safe : Client.Safe :=
  Client.exchange_safe level (MaskAt.full 0) theory rfl

end Client

/-! ## The codes of the world -/

/-- The meaning of an existential quantifier over `List (Option Raw)`: the type constructor of the
world inside a built-in one, around the carrier. -/
example (p : List (Option Raw) → Code level) (G : Know) :
    (Code.exists (L := level) (Ty.list (option .carrier)) p).pred G =
      iprop(∃ xs : List (Option Raw), (p xs).pred G) :=
  rfl

/-- The meaning of a universal quantifier over `Option (Raw → Raw)`: the type constructor of the
world outside a built-in one. -/
example (p : Option (Raw → Raw) → Code level) (G : Know) :
    (Code.forall (L := level) (option (.arr .carrier .carrier)) p).pred G =
      iprop(∀ f : Option (Raw → Raw), (p f).pred G) :=
  rfl

/-- The meaning of an existential quantifier over the types of data themselves. -/
example (p : Type → Code level) (G : Know) :
    (Code.exists (L := level) Ty.types p).pred G = iprop(∃ V : Type, (p V).pred G) :=
  rfl

/-- A code of the three fragments and the ask: the handle of the code `p` in the namespace `N`,
and the call claim `a` next to the fact `φ`, under the conjunction. -/
def handleAndClaim (p : Code level) (N : Name → Prop) (a : CallClaim) (φ : Prop) : Code level :=
  (p.inv N).and ((Code.call a).sep (Code.pure φ))

/-- The code of the three fragments reads at every knowledge as its meaning. -/
theorem read_handleAndClaim (p : Code level) (N : Name → Prop) (a : CallClaim) (φ : Prop)
    (G : Know) :
    level.eval G (handleAndClaim p N a φ).form = iprop(p.handle N ∧ (G a ∗ ⌜φ⌝)) :=
  (handleAndClaim p N a φ).read G

end Formula.Link
end NoStepIndex

end
