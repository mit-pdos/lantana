import NoStepIndex.ProgramLogic.Formula.Invariants
import NoStepIndex.ProgramLogic.Formula.Binders
import NoStepIndex.HeapLang.Adequacy

/-! # The HeapLang world of the formula examples

The formula language (`ProgramLogic/Formula/`, `docs/two-foundations.md` §5) at one world, shared
by the examples of `Examples/ProgramLogic/Formula/` and `Examples/ProgramLogic/Modules/`:
HeapLang, the ranks the ordinals `Ordinals.Ordinal.{0}`, the base of the heap with no further
first-order ghost state, the signature of two fragments, the handles of invariants and the
connectives, and the ground level of the rank `0` made from their algebras (`Level.ground`,
`ProgramLogic/Formula/Invariants.lean`). Every name of every rank is a formula.

**The universes.** The ranks are in `Type 1`, the language and the base in `Type`, so the
carriers, the formulas and the propositions are in `Type 1`: the tower is one universe above the
data, and a binder ranges over any type of data in `Type`, over these types themselves, and over
the carrier (`Ty`, `ProgramLogic/Formula/Binders.lean`, with no added type constructor:
`TyOps.none`).

**The program parameters.** HeapLang's state interpretation and the postcondition of its forked
threads fit at the least rank, at any ranks and any ghost state (`heapLangProgramRank`,
`HeapLang/Adequacy.lean`). This is the instance that the claims of a level need
(`Level.atLevel`); at the rank `0` its comparison `RankLe Rank.zero (Rank.succ 0)` is found by
instance search.

**The short names.** `Mask` and `full`: the masks below the rank `1` and the full one; `El`: the
elements of the binder codes; `parts`, `sig`: the fragments and the signature; `U`: the formulas;
`GF`: the ghost state, invariants whose names are formulas; `Logic`: the propositions; `Raw`: the
carrier of the rank `0`; `C`: the claims; `Know`: the knowledges; `algebras`, `level`: the
algebras and the level; `domain`: its domain, the names below the rank `1`; `claims`: its claims;
`Global`: a global knowledge; `known`: what is known; `wp`: the weakest precondition at what is
known, these three against the empty ambient call specification (the claims call nothing but
claims); `sub N`: a namespace of the rank `0` is in the domain.

**What the examples share.** `task f a` is the claim of a task: the call `f a` at the full mask,
with the postcondition `True`, a code of a fact. `pt x v` codes the points-to `x ↦ v`, a native
leaf. `makeCell l A c` codes a cell `l` that holds a value `f` next to the persistent family of
the claims `c f a` over the elements `a` of the type `A`; its meaning is stated
(`Encoded.stated`), so that the proof mode sees it where the cell is opened.

| Statement | Here |
|---|---|
| the masks, the binder codes, the signature | `Mask`, `full`, `El`, `parts`, `sig` |
| the world, its level and its claims | `Base`, `U`, `GF`, `Logic`, `C`, `level`, `claims` |
| the fragments installed at the level | `instHandlesLevel`, `instConnectivesLevel` |
| what is known, and the weakest precondition at what is known | `known`, `wp` |
| the claim of a task | `task` |
| the code of a points-to, the code of a cell | `pt`, `makeCell` | -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals

namespace Formula.World

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The masks: the sets of names below the rank `1`. -/
abbrev Mask : Type 1 := MaskAt (0 : Ordinal.{0})

/-- The full mask: every name below the rank `1`. -/
abbrev full : Mask := MaskAt.full 0

/-- The elements of the binder codes, with no added type constructor. -/
abbrev El : Type 1 → Ty TyOps.none.{0} → Type 1 := Ty.El

/-- The fragments of the world: the handles of invariants and the connectives. -/
def parts : Bool → Fragment.{1}
  | false => handles
  | true => logic El

/-- The signature of the world. -/
abbrev sig : Signature.{1} := ⟨Bool, parts⟩

/-- The signature of the names of every rank: the formulas. -/
abbrev U : Type 1 → Type 1 := Form Mask Exp Val sig

/-- The ghost state: invariants whose names are formulas. -/
abbrev GF : Type 1 → Type 1 := Over U RegF

/-- The propositions. -/
abbrev Logic : Type 1 := IProp Ordinal.{0} Base GF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The claims. -/
abbrev C : Type 1 := Claim Mask Exp Val sig Raw

/-- The knowledges. -/
abbrev Know : Type 1 := C → Logic

/-- The handles are the fragment at the slot `false`. -/
instance instFragmentInHandles : FragmentIn handles sig := ⟨false, rfl⟩

/-- The connectives are the fragment at the slot `true`. -/
instance instFragmentInLogic : FragmentIn (logic El) sig := ⟨true, rfl⟩

/-- The algebras of the rank `0`: the handles and the connectives. -/
def algebras : (i : Bool) → Algebra Mask Exp Val sig Base GF (0 : Ordinal.{0}) (sig.part i)
  | false => handlesAlgebra
  | true => logicAlgebra El

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level Mask Exp Val sig Base GF (0 : Ordinal.{0}) := Level.ground algebras

/-- The handles are installed at the level. -/
instance instHandlesLevel : Handles level := { instFragmentInHandles with installed := ⟨rfl⟩ }

/-- The connectives are installed at the level, over the binder codes `Ty TyOps.none`. -/
instance instConnectivesLevel : Connectives level El :=
  { instFragmentInLogic with installed := ⟨rfl⟩ }

/-- The domain of the level: the names below the rank `1`. -/
abbrev domain : NSet (IName Ordinal.{0}) := level.domain

/-- The claims of the level. -/
abbrev claims := level.claims

/-- A global knowledge, against the empty ambient call specification. -/
abbrev Global (G : Know) : Prop := level.Global ∅ G

/-- What is known, against the empty ambient call specification. -/
abbrev known : Know := level.known ∅

/-- The weakest precondition at what is known, against the empty ambient call specification. -/
abbrev wp (E : Mask) (e : Exp) (Q : Val → Logic) : Logic := level.wp ∅ E e Q

/-- The plain weakest precondition of a claim at what is known (`Level.plainWp`). -/
abbrev plain : C → Logic := level.plainWp ∅

/-- The top knowledge: every claim is `True`. -/
abbrev top : Know := fun _ => iprop(True)

/-- The top knowledge is global: it is the meet of nothing. -/
theorem global_top : Global top := Lattice.generated_true

/-- A namespace of the rank `0` is in the domain. -/
theorem sub (N : Name → Prop) : NSet.Subset (nspace 0 N) domain :=
  nspace_subset_below (Rank.lt_succ 0)

/-- **The claim of a task**: the call `f a` at the full mask, with the postcondition `True`. -/
abbrev task (f a : Val) : C :=
  Encoded.claim (L := level) full hl(v(&f) v(&a)) fun _ => Encoded.fact True

/-- **The code of a points-to**: a native leaf. -/
def pt (x : Loc) (v : Val) : Encoded level :=
  Encoded.native iprop(x ↦ v) (fits_pointsTo 0 x (some v))

/-- **The code of a cell**: the cell `l` holds a value `f`, next to the persistent family of the
claims `c f a` over the elements `a` of the type `A`. The meaning is stated. -/
abbrev makeCell (l : Loc) (A : Type) (c : Val → A → C) : Encoded level :=
  (Encoded.existsData fun f : Val =>
    (pt l f).sep (Encoded.forallData fun a : A => Encoded.call (c f a)).box).stated
    fun G => iprop(∃ f : Val, l ↦ f ∗ □ (∀ a : A, G (c f a)))

/-- **Rank inference at what is known**: a masked update of the level over a proposition of the
rank `0` has the rank `Rank.succ 0`, through the decoder at what is known, which is stratified by
an instance (`Level.stratified_known`). -/
example (R : Logic) [HasRank R 0] :
    HasRank (fupd domain (claims.dec known) domain domain R) (Rank.succ 0) :=
  inferInstance

/-- The same for the weakest precondition at what is known, against the empty interface. -/
example (e : Exp) (Φ : Val → Logic) [∀ v, HasRank (Φ v) 0] :
    HasRank (pwp domain (claims.dec known) ∅ ⊥ domain e Φ) (Rank.succ 0) :=
  inferInstance

end Formula.World
end NoStepIndex

end
