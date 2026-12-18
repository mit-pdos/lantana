module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Formula.Updates
public import NoStepIndex.Model.Formula.Reading
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.ProgramLogic.Formula.CallsAlone
public import NoStepIndex.ProgramLogic.Formula.TotalCalls

/-! # The signature of a HeapLang user, and its words

A signature `S : Sig` is what a user of HeapLang chooses once: their resources, their syntax and a
rank. Its fields are the user's extension of the standard core, and nothing else: the first-order
resources beside the heap (`S.Res`; the base is `S.Base`, `HeapBase S.Res`), a ghost constructor
beside the standard one (`S.ExtGF`), node and ask signatures beside the standard ones
(`S.extNodes`, `S.extAsks`) with the algebras of the nodes and the validities of the asks
(`S.extAlgebras`, `S.extValidities`, the validities preserving fitting), and the rank of the
formulas, at least `ω` (`S.rank`, `S.omega_le`).

The whole is defined from the extension, so that there is no signature without the core:
- the nodes, `S.nodes`: the handles of invariants and the connectives over the standard type
  codes (`Sig.stdNodes`), and the user's;
- the asks, `S.asks`: the calls of HeapLang, the total calls and the stored updates
  (`Sig.stdAsks`), and the user's;
- the ghost constructor, `S.GF`: the invariants and the saved propositions over the formulas
  (`Sig.StdGF`), and the user's, composed by `GProd`;
- the level, `S.level`: the ground level of the standard algebras and the user's;
- the theory, `S.theory`: the calls against no call specification, the total calls, the stored
  updates, and the user's validities.
Each is a definition of the extension (`Sig.nodesOf`, `Sig.asksOf`, `Sig.GFOf`, `Sig.levelOf`,
`Sig.theoryOf`) applied to the fields, and every part of the core is an instance about that
definition, stated once: so instance search finds the core at a variable signature with no
binder, and finds the user's memberships and installations at a concrete one from those of the
extension (`Sig.nodesOf_fragmentIn`, `Sig.GFOf.ghostIn`, `Sig.levelOf_algebraIn`,
`Sig.theoryOf_validityIn`), with no unfolding of a sum in a goal.

The words of a signature are abbreviations of the model's and the program logic's constants at
its parameters, each with one unfolding: `S.iProp`, `S.Fm`, `S.Claim`, `S.Know`, `S.Code`,
`S.bound`, `S.known`, the masked update `S.fupdAt G E₁ E₂ P` at a knowledge and `S.fupd E₁ E₂ P`
at what is known, the weakest preconditions `S.gwpAt G J r g E e Φ`, `S.wpAt G J E e Φ`,
`S.wp E e Φ` (at what is known, against no call), `S.twpAt G E e Φ` and `S.twp E e Φ`. The
updates and weakest preconditions unfold to `fupd`, `gwp`, `pwp` and `twp` at `S.bound` and
`S.level.dec G`, so that a goal stated with them shows `S.bound` and `S.known`; they are those of
the level's and the theory's words (`Level.fupdAt`, `Theory.wp`, `Model/Formula/Syntax.lean`,
`ProgramLogic/Formula/Calls.lean`) by unfolding, and every rule of either applies to both.
The bound of every signature contains `ω`, so every finite rank (`RankIn.of_omega`): a library at
a variable signature writes no hypothesis on a finite rank.

## Main statements
`Sig`, `Sig.level`, `Sig.theory`, `Sig.wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open Ordinals Ordinals.Ordinal
open Formula

/-! ## The standard core -/

namespace Sig

/-- The elements of the standard type codes of the connectives. -/
abbrev El : Type 1 → Ty TyOps.none.{0} → Type 1 := Ty.El

/-- The standard nodes: the handles of invariants and the connectives. -/
abbrev stdNodes : Signature.{1} := Signature.single handles ⊕ₛ Signature.single (connectives El)

/-- The standard asks: the calls of HeapLang, the total calls and the stored updates. -/
abbrev stdAsks : Signature.{1} :=
  callsOnly Exp Val ⊕ₛ Signature.single (totalCalls Exp Val) ⊕ₛ Signature.single updates

/-- The standard ghost constructor over the labels `U`: the invariants and the saved
propositions. -/
abbrev StdGF (U : Type 1 → Type 1) : Type 1 → Type 1 :=
  GProd (Over U RegF) (GNamed (Over U SavedF))

/-! ## The whole, as a definition of the extension -/

/-- The nodes of a signature whose own nodes are `N`: the standard ones and `N`. -/
def nodesOf (N : Signature.{1}) : Signature.{1} := stdNodes ⊕ₛ N

/-- The asks of a signature whose own asks are `Q`: the standard ones and `Q`. -/
def asksOf (Q : Signature.{1}) : Signature.{1} := stdAsks ⊕ₛ Q

/-- The ghost constructor of a signature whose own nodes, asks and ghost constructor are `N`, `Q`
and `F`: the standard one over its formulas, and `F`. -/
def GFOf (N Q : Signature.{1}) (F : Type 1 → Type 1) : Type 1 → Type 1 :=
  GProd (StdGF (Form (nodesOf N) (asksOf Q))) F

section Parts
variable {N Q : Signature.{1}} {F : Type 1 → Type 1} [∀ X, UCMRA (F X)]

/-- The algebra of the ghost constructor, given once: the type of every carrier mentions it. -/
instance (priority := high) GFOf.instUCMRA (X : Type 1) : UCMRA (GFOf N Q F X) := by
  unfold GFOf; infer_instance

/-- The ghost constructor holds the invariants of the formulas. -/
instance GFOf.invIn : InvIn (GFOf N Q F) (Form (nodesOf N) (asksOf Q)) := by
  unfold GFOf; infer_instance

/-- The ghost constructor holds the saved propositions of the formulas. -/
instance GFOf.ghostIn_saved :
    GhostIn (GNamed (Over (Form (nodesOf N) (asksOf Q)) SavedF)) (GFOf N Q F) := by
  unfold GFOf; infer_instance

/-- A component of the user's ghost constructor is one of the whole. -/
instance GFOf.ghostIn {F' : Type 1 → Type 1} [∀ X, UCMRA (F' X)] [h : GhostIn F' F] :
    GhostIn F' (GFOf N Q F) :=
  fun X => @Component.right _ _ _ _ _ _ (h X)

/-- The handles are nodes. -/
instance handles_fragmentIn : FragmentIn handles.{1} (nodesOf N) := by
  unfold nodesOf; infer_instance

/-- The connectives are nodes. -/
instance connectives_fragmentIn : FragmentIn (connectives El) (nodesOf N) := by
  unfold nodesOf; infer_instance

/-- A node of the user's is a node of the whole. -/
instance nodesOf_fragmentIn {F' : Fragment.{1}} [h : FragmentIn F' N] :
    FragmentIn F' (nodesOf N) :=
  FragmentIn.right (h := h)

/-- The calls of HeapLang are asks. -/
instance calls_fragmentIn : FragmentIn (calls Exp Val) (asksOf Q) := by
  unfold asksOf; infer_instance

/-- The total calls of HeapLang are asks. -/
instance totalCalls_fragmentIn : FragmentIn (totalCalls Exp Val) (asksOf Q) := by
  unfold asksOf; infer_instance

/-- The stored updates are asks. -/
instance updates_fragmentIn : FragmentIn updates (asksOf Q) := by
  unfold asksOf; infer_instance

/-- An ask of the user's is an ask of the whole. -/
instance asksOf_fragmentIn {F' : Fragment.{1}} [h : FragmentIn F' Q] :
    FragmentIn F' (asksOf Q) :=
  FragmentIn.right (h := h)

end Parts

/-- The algebras of the standard nodes at the rank `r`: the handles and the connectives. -/
abbrev stdAlgebras {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
    [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] (r : Ordinal.{0}) : Algebras S A B GF r stdNodes :=
  (Algebras.single handlesAlgebra).sum (.single (connectivesAlgebra El))

/-- The validities of the standard asks at the level `L`: the calls against no call
specification, the total calls and the stored updates. -/
abbrev stdValidities {S A : Signature.{1}} {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
    {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{0}}
    (L : Level S A B GF r) : Validities L stdAsks :=
  (Validities.single (callsValidity L ∅)).sum
    ((Validities.single (totalCallsValidity Exp Val L)).sum (.single (updatesValidity L)))

/-- The level of a signature: the ground level of the rank `r` of the standard algebras and the
user's, `algs`. -/
def levelOf (Res : Type) [UCMRA Res] (F : Type 1 → Type 1) [∀ X, UCMRA (F X)]
    (N Q : Signature.{1}) (r : Ordinal.{0})
    (algs : Algebras (nodesOf N) (asksOf Q) (HeapBase Res) (GFOf N Q F) r N) :
    Level (nodesOf N) (asksOf Q) (HeapBase Res) (GFOf N Q F) r :=
  Level.ground ((stdAlgebras r).sum algs)

/-- The theory of a signature: the standard validities and the user's, `vals`. -/
def theoryOf (Res : Type) [UCMRA Res] (F : Type 1 → Type 1) [∀ X, UCMRA (F X)]
    (N Q : Signature.{1}) (r : Ordinal.{0})
    (algs : Algebras (nodesOf N) (asksOf Q) (HeapBase Res) (GFOf N Q F) r N)
    (vals : Validities (levelOf Res F N Q r algs) Q) : Theory (levelOf Res F N Q r algs) :=
  ((stdValidities (levelOf Res F N Q r algs)).sum vals).theory

section Whole
variable {Res : Type} [UCMRA Res] {F : Type 1 → Type 1} [∀ X, UCMRA (F X)] {N Q : Signature.{1}}
  {r : Ordinal.{0}} {algs : Algebras (nodesOf N) (asksOf Q) (HeapBase Res) (GFOf N Q F) r N}

/-- The handles are installed at the level. -/
instance levelOf_handles : Handles (levelOf Res F N Q r algs) :=
  ⟨rfl⟩

/-- The connectives over the standard type codes are installed at the level. -/
instance levelOf_connectives : Connectives (levelOf Res F N Q r algs) El :=
  ⟨⟨rfl⟩⟩

/-- An algebra of the user's is installed at the level. -/
instance levelOf_algebraIn {F' : Fragment.{1}} [FragmentIn F' N]
    {alg : Algebra (nodesOf N) (asksOf Q) (HeapBase Res) (GFOf N Q F) r F'}
    [h : AlgebraOf algs alg] : AlgebraIn (levelOf Res F N Q r algs) alg :=
  ⟨h.agrees⟩

variable {vals : Validities (levelOf Res F N Q r algs) Q}

/-- The calls of HeapLang are installed in the theory, against no call specification. -/
instance theoryOf_calls :
    Calls (theoryOf Res F N Q r algs vals) (∅ : CallSpec (HeapBase Res) (GFOf N Q F) Exp Val) :=
  ⟨⟨rfl⟩⟩

/-- The total calls of HeapLang are installed in the theory. -/
instance theoryOf_totalCalls : TotalCalls (theoryOf Res F N Q r algs vals) Exp :=
  ⟨⟨rfl⟩⟩

/-- The stored updates are installed in the theory. -/
instance theoryOf_updates : Updates (theoryOf Res F N Q r algs vals) :=
  ⟨rfl⟩

/-- A validity of the user's is installed in the theory. -/
instance theoryOf_validityIn {F' : Fragment.{1}} [FragmentIn F' Q]
    {V : Validity (levelOf Res F N Q r algs) F'} [h : ValidityOf vals V] :
    ValidityIn (theoryOf Res F N Q r algs vals) V :=
  ⟨h.agrees⟩

/-- The theory preserves fitting when the user's validities do. -/
instance theoryOf_preservesFits [vals.PreservesFitsAll] :
    (theoryOf Res F N Q r algs vals).PreservesFits :=
  have h : ((stdValidities (levelOf Res F N Q r algs)).sum vals).PreservesFitsAll := inferInstance
  ⟨fun i => (h.validity_preservesFitsAll i).preservesFits _⟩

end Whole

end Sig

/-! ## The signature -/

/-- The signature of a HeapLang user: their first-order resources, ghost constructor, nodes and
asks beside the standard ones, with the algebras of the nodes and the validities of the asks, and
the rank of the formulas, at least `ω`. -/
structure Sig where
  /-- The first-order resources beside the heap. -/
  Res : Type
  /-- Their algebra. -/
  [instUCMRARes : UCMRA Res]
  /-- The ghost constructor beside the standard one. -/
  ExtGF : Type 1 → Type 1
  /-- Its algebra. -/
  [instUCMRAExtGF : ∀ X, UCMRA (ExtGF X)]
  /-- The nodes beside the standard ones. -/
  extNodes : Signature.{1}
  /-- The asks beside the standard ones. -/
  extAsks : Signature.{1}
  /-- The rank of the formulas. -/
  rank : Ordinal.{0}
  /-- The rank is at least `ω`. -/
  [omega_le : RankLe ω rank]
  /-- The algebras of the nodes beside the standard ones. -/
  extAlgebras : Algebras (Sig.nodesOf extNodes) (Sig.asksOf extAsks) (HeapBase Res)
    (Sig.GFOf extNodes extAsks ExtGF) rank extNodes
  /-- The validities of the asks beside the standard ones. -/
  extValidities : Validities (Sig.levelOf Res ExtGF extNodes extAsks rank extAlgebras) extAsks
  /-- They preserve fitting. -/
  [extValidities_preservesFits : extValidities.PreservesFitsAll]

attribute [instance] Sig.instUCMRARes Sig.instUCMRAExtGF Sig.omega_le
  Sig.extValidities_preservesFits

namespace Sig
variable (S : Sig)

/-! ## The whole of a signature -/

/-- The nodes: the standard ones and the user's. -/
abbrev nodes : Signature.{1} := nodesOf S.extNodes

/-- The asks: the standard ones and the user's. -/
abbrev asks : Signature.{1} := asksOf S.extAsks

/-- The base: the heap and the first-order resources. -/
abbrev Base : Type := HeapBase S.Res

/-- The ghost constructor: the standard one and the user's. -/
abbrev GF : Type 1 → Type 1 := GFOf S.extNodes S.extAsks S.ExtGF

/-- The level of the rank of the signature. -/
abbrev level : Level S.nodes S.asks S.Base S.GF S.rank :=
  levelOf S.Res S.ExtGF S.extNodes S.extAsks S.rank S.extAlgebras

/-- The theory. -/
abbrev theory : Theory S.level :=
  theoryOf S.Res S.ExtGF S.extNodes S.extAsks S.rank S.extAlgebras S.extValidities

/-! ## The words -/

/-- The propositions. -/
abbrev iProp : Type 1 := NoStepIndex.iProp S.Base S.GF

/-- The formulas. -/
abbrev Fm : Type 1 := Form S.nodes S.asks (Carrier S.Base S.GF S.rank)

/-- The claims. -/
abbrev Claim : Type 1 := Formula.Claim S.nodes S.asks (Carrier S.Base S.GF S.rank)

/-- The knowledges. -/
abbrev Know : Type 1 := S.Claim → S.iProp

/-- The codes. -/
abbrev Code : Type 1 := Formula.Code S.level

/-- The bound, `.rank (Rank.succ S.rank)`: it contains the rank of the signature, so `ω` and
every finite rank. -/
abbrev bound : Bound Ordinal.{0} := S.level.bound

/-- What is known: the one knowledge of the theory. -/
abbrev known : S.Know := S.theory.known

/-- The masked update at the knowledge `G`. -/
abbrev fupdAt (G : S.Know) (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  NoStepIndex.fupd S.bound (S.level.dec G) E₁ E₂ P

/-- The masked update at what is known. -/
abbrev fupd (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.fupdAt S.known E₁ E₂ P

/-- The weakest precondition at the knowledge `G`, against `J`, with the coinduction hypotheses
`r` and `g`. -/
abbrev gwpAt (G : S.Know) (J : CallSpec S.Base S.GF Exp Val)
    (r g : Conf S.Base S.GF Exp Val → S.iProp) (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) :
    S.iProp :=
  gwp S.bound (S.level.dec G) J r g E e Φ

/-- The weakest precondition at the knowledge `G`, against `J`, with no hypothesis. -/
abbrev wpAt (G : S.Know) (J : CallSpec S.Base S.GF Exp Val) (E : NSet Name) (e : Exp)
    (Φ : Val → S.iProp) : S.iProp :=
  pwp S.bound (S.level.dec G) J ⊥ E e Φ

/-- The weakest precondition at what is known, against no call. -/
abbrev wp (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.wpAt S.known ∅ E e Φ

/-- The total weakest precondition at the knowledge `G`. -/
abbrev twpAt (G : S.Know) (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  NoStepIndex.twp S.bound (S.level.dec G) E e Φ

/-- The total weakest precondition at what is known. -/
abbrev twp (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.twpAt S.known E e Φ

end Sig

end NoStepIndex

end
