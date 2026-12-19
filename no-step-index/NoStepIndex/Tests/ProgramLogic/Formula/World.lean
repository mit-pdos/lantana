module

public import NoStepIndex.ProgramLogic.Formula.Replacement
public import NoStepIndex.ProgramLogic.Formula.CallsAlone
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.HeapLang.Adequacy

/-! # The HeapLang world of the tests of the formula tier

The formula language (`docs/two-foundations.md` §5) at one world, shared by the tests of
`Tests/ProgramLogic/Formula/` and the limits of `Limits/ProgramLogic/`: HeapLang, the ranks the
ordinals, the heap as the base, the handles of invariants and the connectives as the nodes, the
calls of `ProgramLogic/Formula/Calls.lean` as the one ask, the ground level of the rank `0` made
from the algebras of the nodes (`Level.ground`), and the theory of the calls alone
(`callsTheory`). The labels of every rank are the formulas themselves (`Form`), so `invP` and
`Code.native` give one label to a native body. The ranks are in `Type 1` and the data in
`Type`, so a binder ranges over any type of data, over these types themselves and over the
carrier. `known`, `wp` and `plain` are against the empty ambient call specification: the claims
call nothing but claims. The masked updates and the weakest preconditions of the level are under
its bound (`Level.bound`), which contains the rank `0` of its invariants, and adequacy takes them
there. A mask is a set of names and the full mask is `NSet.univ`: the world declares nothing about
masks or bounds. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals

namespace Tests.ProgramLogic.Formula.World
open NoStepIndex.Formula

/-- The base: the heap, and no further first-order ghost state. -/
abbrev Base : Type := HeapBase Unit

/-- The elements of the type codes, with no added type constructor. -/
abbrev El : Type 1 → Ty TyOps.none.{0} → Type 1 := Ty.El

/-- The node fragments of the world: the handles of invariants and the connectives. -/
def nodeParts : Bool → Fragment.{1}
  | false => handles
  | true => connectives El

/-- The node signature of the world. -/
abbrev nodes : Signature.{1} := ⟨Bool, nodeParts⟩

/-- The ask signature of the world: the calls alone. -/
abbrev asks : Signature.{1} := callsOnly Exp Val

/-- The labels of every rank: the formulas. -/
abbrev U : Type 1 → Type 1 := Form nodes asks

/-- The ghost state: invariants whose labels are formulas. -/
abbrev GF : Type 1 → Type 1 := Over U RegF

/-- The propositions of the world. -/
abbrev WProp : Type 1 := iProp Base GF

/-- The carrier of the rank `0`. -/
abbrev Raw : Type 1 := Carrier Base GF (0 : Ordinal.{0})

/-- The claims of the world. -/
abbrev Claim : Type 1 := Formula.Claim nodes asks Raw

/-- The local call claims. -/
abbrev CallClaim : Type 1 := Args (calls Exp Val) Raw (U Raw)

/-- The knowledges. -/
abbrev Know : Type 1 := Claim → WProp

/-- The handles are the fragment at the slot `false`. -/
instance : FragmentIn handles nodes := ⟨false, rfl⟩

/-- The connectives are the fragment at the slot `true`. -/
instance : FragmentIn (connectives El) nodes := ⟨true, rfl⟩

/-- The algebras of the rank `r`: the handles and the connectives. -/
def algebrasAt (r : Ordinal.{0}) : (i : Bool) → Algebra nodes asks Base GF r (nodes.part i)
  | false => handlesAlgebra
  | true => connectivesAlgebra El

/-- The level: the ground level of the rank `0`, made from the algebras. -/
abbrev level : Level nodes asks Base GF (0 : Ordinal.{0}) := Level.ground (algebrasAt 0)

/-- The handles are installed at the level. -/
instance : Handles level := ⟨rfl⟩

/-- The connectives are installed at the level, over the type codes `Ty TyOps.none`. -/
instance : Connectives level El := ⟨⟨rfl⟩⟩

/-- The theory: the calls alone, against the empty ambient call specification. -/
abbrev theory : Theory level := callsTheory level ∅

/-- A generated knowledge of the theory. -/
abbrev Generated (G : Know) : Prop := theory.Generated G

/-- What is known in the theory. -/
abbrev known : Know := theory.known

/-- The weakest precondition at what is known, against the empty ambient call specification. -/
abbrev wp (E : NSet Name) (e : Exp) (Φ : Val → WProp) : WProp := theory.wp E e Φ

/-- The plain weakest precondition of a call claim at what is known (`Theory.plain`). -/
abbrev plain : CallClaim → WProp := theory.plain

/-- What is known with the call claims replaced by their plain weakest preconditions. -/
abbrev plainKnown : Know := theory.plainKnown

/-- The top knowledge: every claim is `True`. -/
abbrev top : Know := fun _ => iprop(True)

/-- The triple claim of codes at the level of the world, `Code.tripleClaim` at `level` written by
its definition, so that a claim defined by it unifies with the claim of a lemma about
`Code.tripleClaim`. -/
abbrev tripleClaim (E : NSet Name) (e : Exp) (p : Code level) (q : Val → Code level) :
    CallClaim :=
  Formula.tripleClaim E e p.form fun w => (q w).form

/-- The call claim of codes at the level of the world: the triple claim whose precondition is
`True`, `Code.callClaim` at `level`. -/
abbrev callClaim (E : NSet Name) (e : Exp) (p : Val → Code level) : CallClaim :=
  World.tripleClaim E e (.native iprop(True) (fits_true 0)) p

/-- The claim of a task: the call `f a` at the full mask, with the postcondition `True`. -/
abbrev task (f a : Val) : CallClaim :=
  World.callClaim NSet.univ hl(v(&f) v(&a)) fun _ => Code.pure True

/-- The code of a points-to: a native leaf. -/
abbrev pt (l : Loc) (v : Val) : Code level :=
  Code.native iprop(l ↦ v) (fits_pointsTo 0 l (some v))

/-- The code of a cell: the cell `l` holds a value `f`, next to the persistent family of the
claims `ι f a` over the elements `a` of `α`. -/
abbrev makeCell (l : Loc) (α : Type) (ι : Val → α → CallClaim) : Code level :=
  Code.existsData fun f : Val =>
    (pt l f).sep (Code.forallData fun a : α => Code.call (ι f a)).box

/-- The theory preserves fitting at the rank `1`, by instance search. -/
example : theory.PreservesFits := inferInstance

/-- Rank inference at what is known: a masked update under the bound of the level, over a
proposition of rank `0`, has rank `Rank.succ 0` at every pair of masks, through the decoder at what
is known (`Theory.interp_known_stratified`). -/
example (R : WProp) [HasRank R 0] (E₁ E₂ : NSet Name) :
    HasRank (level.fupdAt known E₁ E₂ R) (Rank.succ 0) :=
  inferInstance

/-- The same for the weakest precondition at what is known, against the empty call
specification, at every mask. -/
example (E : NSet Name) (e : Exp) (Φ : Val → WProp) [∀ v, HasRank (Φ v) 0] :
    HasRank (wp E e Φ) (Rank.succ 0) :=
  inferInstance

end Tests.ProgramLogic.Formula.World
end NoStepIndex

end
