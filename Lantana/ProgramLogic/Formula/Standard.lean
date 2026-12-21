/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Model.Formula.Updates
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Connectives
public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Model.Ghost.Saved
public import Lantana.Lib.GhostMap
public import Lantana.Lib.Heap.Heap
public import Lantana.ProgramLogic.Formula.CallsAlone

/-! # The standard core of a signature

The parts of a signature that every language shares, as plain definitions of what a user adds
and of the language: a language's signature (HeapLang's `Lantana.Sig`) is built from them at its
own fixed base `Core` and its expressions and values, and a signature of another language from
the same definitions at its own. The standard nodes are the handles of invariants and the
connectives (`stdNodes`); the standard asks are the live calls of the language and the stored
updates (`stdAsks`); the standard ghost constructor holds the invariants and the saved
propositions (`StdGF`). The whole is a definition of the extension: the base `BaseOf Core Res`
is the language's core beside the user's first-order resources `Res`; the nodes, the asks and
the ghost constructor are the standard ones beside the user's (`nodesOf`, `asksOf`, `GFOf`); the
level is the ground level of the standard algebras and the user's (`levelOf`); the theory holds
the live calls against no call specification, the stored updates and the user's validities
(`theoryOf`). Each part of the core is an instance about these definitions, found at a variable
signature with no unfolding: the memberships of the core and of the user's resources in the
base, the ghost state of invariants, the handles and the connectives, the live calls and the
stored updates of the theory, and its fitting.

Lean's universes are not cumulative, so the user's resources are in the universe of the base,
`Type 2`; `ResOf R₀ R₁ R₂` gathers resources of `Type`, `Type 1` and `Type 2` with no lift, as
a language's standard signature takes them.

## Main statements
`stdNodes`, `stdAsks`, `StdGF`, `ResOf`, `BaseOf`, `nodesOf`, `asksOf`, `GFOf`, `stdAlgebras`,
`stdValidities`, `levelOf`, `theoryOf`, `theoryOf_liveCalls`, `theoryOf_preservesFits`,
`callsRelative_preservesFits` -/

@[expose] public noncomputable section

namespace Lantana
namespace Sig
open Iris Iris.BI Iris.Std ORA NoStepIndex NoStepIndex.Formula Lantana.Formula Lantana.Model
open Iris.ProgramLogic (Language EvContext)
open Ordinals (Ordinal)

universe w

/-! ## The standard core -/

/-- The elements of the standard type codes, those with no operation of their own
(`TyOps.none`): the argument of the connectives of a signature. -/
abbrev El : Type 3 → Ty TyOps.none.{2} → Type 3 := Ty.El

/-- The standard nodes: the handles of invariants and the connectives. -/
abbrev stdNodes : Signature.{3} := Signature.single handles ⊕ₛ Signature.single (connectives El)

/-- The standard asks of a language of expressions `Expr` and values `Val`: its live calls and
the stored updates. -/
abbrev stdAsks (Expr Val : Type) : Signature.{3} :=
  callsOnly Expr Val ⊕ₛ Signature.single updates

/-- The standard ghost constructor over the labels `U`: the invariants and the saved
propositions. -/
abbrev StdGF (U : Type 3 → Type 3) : Type 3 → Type 3 :=
  GProd (Over U RegF) (GNamed (Over U SavedF))

/-! ## The user's resources -/

/-- The first-order resources of a user, by universe: `R₀` in `Type`, `R₁` in `Type 1` (over
layers or measures), `R₂` in `Type 2` (over fuel). A definition, with one membership instance
per part, so that a membership is found in one step. -/
def ResOf (R₀ : Type) (R₁ : Type 1) (R₂ : Type 2) : Type 2 := R₀ × R₁ × R₂

section Res
variable {R₀ : Type} {R₁ : Type 1} {R₂ : Type 2} [UCMRA R₀] [UCMRA R₁] [UCMRA R₂]

/-- Found in one step. -/
instance ResOf.instUCMRA : UCMRA (ResOf R₀ R₁ R₂) := by
  unfold ResOf; infer_instance

/-- An algebra of the resources in `Type`. -/
instance ResOf.component₀ {A : Type w} [UCMRA A] [Component A R₀] :
    Component A (ResOf R₀ R₁ R₂) :=
  Component.left (B₂ := R₁ × R₂)

/-- An algebra of the resources in `Type 1`. -/
instance ResOf.component₁ {A : Type w} [UCMRA A] [Component A R₁] :
    Component A (ResOf R₀ R₁ R₂) :=
  haveI : Component A (R₁ × R₂) := Component.left
  Component.right (B₁ := R₀) (B₂ := R₁ × R₂)

/-- An algebra of the resources in `Type 2`. -/
instance ResOf.component₂ {A : Type w} [UCMRA A] [Component A R₂] :
    Component A (ResOf R₀ R₁ R₂) :=
  haveI : Component A (R₁ × R₂) := Component.right
  Component.right (B₁ := R₀) (B₂ := R₁ × R₂)

variable {K : Type} {V : Type w} {H : Type w → Type w} [LawfulFiniteMap H K]

/-- A ghost map of the resources in `Type`. -/
instance ResOf.ghostMapIn₀ [GhostMapIn K V H R₀] : GhostMapIn K V H (ResOf R₀ R₁ R₂) :=
  { toComponent := ResOf.component₀ }

/-- A ghost map of the resources in `Type 1`. -/
instance ResOf.ghostMapIn₁ [GhostMapIn K V H R₁] : GhostMapIn K V H (ResOf R₀ R₁ R₂) :=
  { toComponent := ResOf.component₁ }

/-- A ghost map of the resources in `Type 2`. -/
instance ResOf.ghostMapIn₂ [GhostMapIn K V H R₂] : GhostMapIn K V H (ResOf R₀ R₁ R₂) :=
  { toComponent := ResOf.component₂ }

end Res

/-! ## The whole, as a definition of the extension -/

/-- The base of a signature of a language whose fixed base is `Core`, and whose user's
first-order resources are `Res`. -/
def BaseOf (Core : Type 2) (Res : Type 2) : Type 2 := Core × Res

section Base
variable {Core : Type 2} [UCMRA Core] {Res : Type 2} [UCMRA Res]

/-- Found in one step: the type of every proposition mentions it, and every search for an algebra
of the propositions would otherwise take the product apart. -/
instance BaseOf.instUCMRA : UCMRA (BaseOf Core Res) := by
  unfold BaseOf; infer_instance

/-- An algebra of the core. -/
instance BaseOf.componentCore {A : Type w} [UCMRA A] [Component A Core] :
    Component A (BaseOf Core Res) :=
  Component.left (B₂ := Res)

/-- An algebra of the user's resources. -/
instance BaseOf.component {A : Type w} [UCMRA A] [Component A Res] :
    Component A (BaseOf Core Res) :=
  Component.right (B₁ := Core)

/-- The cells of the model, in the core. -/
instance BaseOf.modelIn {Idx : Type} [ModelIn Idx Core] : ModelIn Idx (BaseOf Core Res) :=
  { toComponent := BaseOf.componentCore }

/-- The cells of the trace layer, in the core. -/
instance BaseOf.traceIn {Expr State Event : Type} [TraceIn Expr State Event Core] :
    TraceIn Expr State Event (BaseOf Core Res) :=
  { toComponent := BaseOf.componentCore }

/-- A heap of the language, in the core. -/
instance BaseOf.heapIn {Loc Val : Type} {H : Type → Type} [LawfulFiniteMap H Loc]
    [HeapIn Loc Val H Core] : HeapIn Loc Val H (BaseOf Core Res) :=
  { toComponent := BaseOf.componentCore }

/-- A ghost map of the user's resources. -/
instance BaseOf.ghostMapIn {K : Type} {V : Type w} {H : Type w → Type w} [LawfulFiniteMap H K]
    [GhostMapIn K V H Res] : GhostMapIn K V H (BaseOf Core Res) :=
  { toComponent := BaseOf.component }

/-- Found in one step, keyed on the base: the proof mode asks it at every hypothesis it drops,
and the search would otherwise go through the algebras of the base and of the ghost constructor.
Keyed on `BaseOf`, not on a signature's word, so that it fires at a signature written out, whose
words reduce. -/
instance BaseOf.instBIAffine {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] :
    BIAffine (iProp (BaseOf Core Res) GF) :=
  inferInstance

end Base

/-- The nodes of a signature whose own nodes are `N`: the standard ones and `N`. -/
def nodesOf (N : Signature.{3}) : Signature.{3} := stdNodes ⊕ₛ N

/-- The asks of a signature of the language of `Expr` and `Val` whose own asks are `Q`: the
standard ones and `Q`. -/
def asksOf (Expr Val : Type) (Q : Signature.{3}) : Signature.{3} := stdAsks Expr Val ⊕ₛ Q

/-- The ghost constructor of a signature of the language of `Expr` and `Val` whose own nodes,
asks and ghost constructor are `N`, `Q` and `F`: the standard one over its formulas, and `F`. -/
def GFOf (Expr Val : Type) (N Q : Signature.{3}) (F : Type 3 → Type 3) : Type 3 → Type 3 :=
  GProd (StdGF (Form (nodesOf N) (asksOf Expr Val Q))) F

section Parts
variable {Expr Val : Type} {N Q : Signature.{3}} {F : Type 3 → Type 3} [∀ X, UCMRA (F X)]

/-- Found in one step: the type of every carrier mentions it. -/
instance GFOf.instUCMRA (X : Type 3) : UCMRA (GFOf Expr Val N Q F X) := by
  unfold GFOf; infer_instance

/-- The invariants over the formulas of the signature. -/
instance GFOf.invIn : InvIn (GFOf Expr Val N Q F) (Form (nodesOf N) (asksOf Expr Val Q)) := by
  unfold GFOf; infer_instance

/-- The saved propositions over the formulas of the signature. -/
instance GFOf.ghostIn_saved :
    GhostIn (GNamed (Over (Form (nodesOf N) (asksOf Expr Val Q)) SavedF))
      (GFOf Expr Val N Q F) := by
  unfold GFOf; infer_instance

/-- A ghost constructor of the user's. -/
instance GFOf.ghostIn {F' : Type 3 → Type 3} [∀ X, UCMRA (F' X)] [GhostIn F' F] :
    GhostIn F' (GFOf Expr Val N Q F) :=
  fun X => Component.right (A := F' X) (B₁ := StdGF (Form (nodesOf N) (asksOf Expr Val Q)) X)

/-- The handles are nodes of the signature. -/
instance handles_fragmentIn : FragmentIn handles.{3} (nodesOf N) := by
  unfold nodesOf; infer_instance

/-- The connectives are nodes of the signature. -/
instance connectives_fragmentIn : FragmentIn (connectives El) (nodesOf N) := by
  unfold nodesOf; infer_instance

/-- A node of the user's is a node of the signature. -/
instance nodesOf_fragmentIn {F' : Fragment.{3}} [h : FragmentIn F' N] :
    FragmentIn F' (nodesOf N) :=
  FragmentIn.right (h := h)

/-- The live calls are asks of the signature. -/
instance liveCalls_fragmentIn : FragmentIn (liveCalls Expr Val) (asksOf Expr Val Q) := by
  unfold asksOf; infer_instance

/-- The stored updates are asks of the signature. -/
instance updates_fragmentIn : FragmentIn updates.{3} (asksOf Expr Val Q) := by
  unfold asksOf; infer_instance

/-- An ask of the user's is an ask of the signature. -/
instance asksOf_fragmentIn {F' : Fragment.{3}} [h : FragmentIn F' Q] :
    FragmentIn F' (asksOf Expr Val Q) :=
  FragmentIn.right (h := h)

end Parts

/-- The algebras of the standard nodes at the rank `r`: the handles and the connectives. -/
abbrev stdAlgebras {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
    [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] (r : Ordinal.{2}) :
    Algebras S A B GF r stdNodes :=
  (Algebras.single handlesAlgebra).sum (.single (connectivesAlgebra El))

section Validities
variable {Expr Val : Type} {State Event : Type} [Language Expr State Event Val] {Ectx : Type}
  [EvContext Expr Ectx] [Crash Expr State Event Val] {S A : Signature.{3}} {B : Type 2}
  [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {Idx : Type}
  [ModelIn Idx B] [Fairness.Assumptions Idx Expr State] [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] {r : Ordinal.{2}}

/-- The validities of the standard asks at the level `L`: the live calls against no call
specification, and the stored updates. -/
abbrev stdValidities (L : Level S A B GF r) : Validities L (stdAsks Expr Val) :=
  (Validities.single (callsValidity L ∅)).sum (.single (updatesValidity L))

end Validities

/-- The level of a signature of the language of `Expr` and `Val` at the core `Core`: the ground
level of the rank `r` of the standard algebras and the user's, `algs`. -/
def levelOf (Expr Val : Type) (Core : Type 2) [UCMRA Core] (Res : Type 2) [UCMRA Res]
    (F : Type 3 → Type 3) [∀ X, UCMRA (F X)] (N Q : Signature.{3}) (r : Ordinal.{2})
    (algs : Algebras (nodesOf N) (asksOf Expr Val Q) (BaseOf Core Res) (GFOf Expr Val N Q F) r N) :
    Level (nodesOf N) (asksOf Expr Val Q) (BaseOf Core Res) (GFOf Expr Val N Q F) r :=
  Level.ground ((stdAlgebras r).sum algs)

section Theory
variable (Expr Val : Type) {State Event : Type} [Language Expr State Event Val] {Ectx : Type}
  [EvContext Expr Ectx] [Crash Expr State Event Val] (Core : Type 2) [UCMRA Core] {Idx : Type}
  [ModelIn Idx Core] [Fairness.Assumptions Idx Expr State] [TraceIn Expr State Event Core]
  (Res : Type 2) [UCMRA Res] (F : Type 3 → Type 3) [∀ X, UCMRA (F X)] (N Q : Signature.{3})
  [LProgramG (BaseOf Core Res) (GFOf Expr Val N Q F) Expr State Event Val] (r : Ordinal.{2})

/-- The theory of a signature: the standard validities and the user's, `vals`. -/
def theoryOf
    (algs : Algebras (nodesOf N) (asksOf Expr Val Q) (BaseOf Core Res) (GFOf Expr Val N Q F) r N)
    (vals : Validities (levelOf Expr Val Core Res F N Q r algs) Q) :
    Theory (levelOf Expr Val Core Res F N Q r algs) :=
  ((stdValidities (levelOf Expr Val Core Res F N Q r algs)).sum vals).theory

end Theory

section Whole
variable {Expr Val : Type} {Core : Type 2} [UCMRA Core] {Res : Type 2} [UCMRA Res]
  {F : Type 3 → Type 3} [∀ X, UCMRA (F X)] {N Q : Signature.{3}} {r : Ordinal.{2}}
  {algs : Algebras (nodesOf N) (asksOf Expr Val Q) (BaseOf Core Res) (GFOf Expr Val N Q F) r N}

/-- The level of a signature has the standard algebra of the handles. -/
instance levelOf_handles : Handles (levelOf Expr Val Core Res F N Q r algs) :=
  ⟨rfl⟩

/-- The level of a signature has the standard algebra of the connectives. -/
instance levelOf_connectives : Connectives (levelOf Expr Val Core Res F N Q r algs) El :=
  ⟨⟨rfl⟩⟩

/-- The level of a signature has the algebras of the user's. -/
instance levelOf_algebraIn {F' : Fragment.{3}} [FragmentIn F' N]
    {alg : Algebra (nodesOf N) (asksOf Expr Val Q) (BaseOf Core Res) (GFOf Expr Val N Q F) r F'}
    [h : AlgebraOf algs alg] : AlgebraIn (levelOf Expr Val Core Res F N Q r algs) alg :=
  ⟨h.agrees⟩

variable {State Event : Type} [Language Expr State Event Val] {Ectx : Type}
  [EvContext Expr Ectx] [Crash Expr State Event Val] {Idx : Type} [ModelIn Idx Core]
  [Fairness.Assumptions Idx Expr State] [TraceIn Expr State Event Core]
  [LProgramG (BaseOf Core Res) (GFOf Expr Val N Q F) Expr State Event Val]
  {vals : Validities (levelOf Expr Val Core Res F N Q r algs) Q}

/-- The live calls are installed in the theory of a signature, against no call
specification. -/
instance theoryOf_liveCalls :
    LiveCalls (theoryOf Expr Val Core Res F N Q r algs vals)
      (∅ : LCallSpec (BaseOf Core Res) (GFOf Expr Val N Q F) Expr Val) :=
  ⟨⟨rfl⟩⟩

/-- The stored updates are installed in the theory of a signature. -/
instance theoryOf_updates : Updates (theoryOf Expr Val Core Res F N Q r algs vals) :=
  ⟨rfl⟩

/-- The validities of the user's are installed in the theory of a signature. -/
instance theoryOf_validityIn {F' : Fragment.{3}} [FragmentIn F' Q]
    {V : Validity (levelOf Expr Val Core Res F N Q r algs) F'} [h : ValidityOf vals V] :
    ValidityIn (theoryOf Expr Val Core Res F N Q r algs vals) V :=
  ⟨h.agrees⟩

/-- The theory of a signature preserves fitting, where the program parameters fit at a rank
below the bound and the user's validities preserve fitting. -/
instance theoryOf_preservesFits {s : Ordinal.{2}}
    [LProgramRank (BaseOf Core Res) (GFOf Expr Val N Q F) Expr State Event Val s]
    [RankLe s (Rank.succ r)] [vals.PreservesFitsAll] :
    (theoryOf Expr Val Core Res F N Q r algs vals).PreservesFits :=
  have h : ((stdValidities (levelOf Expr Val Core Res F N Q r algs)).sum vals).PreservesFitsAll :=
    inferInstance
  ⟨fun i => (h.validity_preservesFitsAll i).preservesFits _⟩

end Whole

end Sig

/-! ## The call specification of a knowledge preserves fitting -/

namespace LClaims
open Iris NoStepIndex
open Iris.ProgramLogic (Language)
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} {Expr State Event Val : Type} [Language Expr State Event Val]
  [LProgramG B GF Expr State Event Val] {C : Type _} {b : Ordinal.{2}}

/-- The licence of a knowledge that fits at `b`, of a family of claims at the rank `b`, preserves
fitting at `b`. -/
theorem AtRank.licence_preservesFits {A : LClaims B GF U Expr Val C} {G : C → iProp B GF}
    (hA : A.AtRank b) (hG : FitsAll b G) : (A.licence G).PreservesFits b :=
  ⟨fun W _ i E e Q hQ => by
    rw [licence_spec]
    exact Fits.exists fun c => (hG c).sep ((fits_pure _ _).sep ((hA.fits_pre G hG c i).sep
      (Fits.forall fun v => (hA.fits_post G hG c i v).wand (hQ v))))⟩

end LClaims

namespace Formula
open Iris NoStepIndex NoStepIndex.Formula
open Iris.ProgramLogic (Language)
open Ordinals (Ordinal)

variable {Expr Val State Event : Type} [Language Expr State Event Val] {S A : Signature.{3}}
  {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {r : Ordinal.{2}}
  [LProgramG B GF Expr State Event Val] [FragmentIn (liveCalls Expr Val) A]

/-- The call specification relative to a knowledge `G` that fits at `Rank.succ r` preserves
fitting at `Rank.succ r`, where the program parameters fit below it and `J` preserves fitting:
the weakest precondition against it fits there (`fits_plwp`). -/
theorem callsRelative_preservesFits (L : Level S A B GF r) {s : Ordinal.{2}}
    [LProgramRank B GF Expr State Event Val s] [RankLe s (Rank.succ r)]
    (J : LCallSpec B GF Expr Val) [J.PreservesFits (Rank.succ r)] {G : L.Know}
    (hG : FitsAll (Rank.succ r) G) : (callsRelative L J G).PreservesFits (Rank.succ r) :=
  haveI : (callsLicence L G).PreservesFits (Rank.succ r) :=
    (L.lclaimsAt_atRank hG).licence_preservesFits
      fun a : L.Local (liveCalls Expr Val) => hG (Claim.inject a)
  inferInstance

end Formula

end Lantana

end
