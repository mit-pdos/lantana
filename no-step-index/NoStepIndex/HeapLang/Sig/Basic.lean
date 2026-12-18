module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Formula.Updates
public import NoStepIndex.Model.Formula.Meaning
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.ProgramLogic.Formula.CallsAlone
public import NoStepIndex.ProgramLogic.Formula.TotalCalls

/-! # The signature of a HeapLang user, and its words

A signature `S : Sig` is what a user of HeapLang chooses once: what they add to the standard core
of the logic, and the rank of the formulas. Its fields are that extension and nothing else, and
say so: the first-order resources beside the heap (`S.ExtRes`), the ghost constructor beside the
standard one (`S.ExtGF`), the node and ask signatures beside the standard ones (`S.extNodes`,
`S.extAsks`) with the algebras of the nodes and the validities of the asks (`S.extAlgebras`,
`S.extValidities`, which preserve fitting), and the rank of the formulas, at least `ω`
(`S.rank`, `S.omega_le`).

A user gets one from `heapSig` (`HeapLang/Sig/Standard.lean`), whose arguments are the fields,
each by default nothing beside the core, and the rank `ω`: `heapSig`, or
`heapSig (ExtGF := GNamed F) (extNodes := .single F')`. A library is stated at a variable signature
`{S : Sig}` and asks what it needs of the whole, in one form for the four kinds:
`[Component A S.Base]`, `[GhostIn F S.GF]`, `[FragmentIn F S.nodes]`, `[FragmentIn F S.asks]`
(and `[AlgebraIn S.level (S.algebra F)]`, `[ValidityIn S.theory V]` for the algebra of its node,
the one it declares, or a validity of its own); instance search finds each at a concrete
signature from the user's extension.

The words a user writes are abbreviations, each with one unfolding to the level's or the theory's
word at the signature (`Model/Formula/Syntax.lean`, `ProgramLogic/Formula/WeakestPre.lean`,
`ProgramLogic/Formula/Calls.lean`, `ProgramLogic/Formula/TotalCalls.lean`); "at" is "at a
knowledge":
- `S.iProp`, the propositions: `iProp S.Base S.GF`;
- `S.Claim`, `S.Know`, `S.Code`, the claims, the knowledges and the codes: `S.level.Claim`,
  `S.level.Know`, `Formula.Code S.level`;
- `S.bound`, the bound, `S.level.bound`; `S.known`, what is known, `S.theory.known`;
- `S.fupdAt G E₁ E₂ P`, the masked update at the knowledge `G`: `S.level.fupdAt G E₁ E₂ P`;
  `S.fupd E₁ E₂ P` at what is known;
- `S.gwpAt G r g E e Φ`, the weakest precondition at `G` with the coinduction hypotheses `r` and
  `g`: `S.level.gwpAt G (S.callsAt G) r g E e Φ`, against the calls at `G`, the runs of the call
  claims that `G` holds (`S.callsAt G`, the licence of `G`);
- `S.wpAt G E e Φ`, the weakest precondition at `G`, `S.gwpAt G ⊥ ⊥ E e Φ`; `S.wp E e Φ` at what
  is known, `S.wpAt S.known E e Φ`;
- `S.twpAt G E e Φ`, the total weakest precondition at `G`: `S.level.twpAt G E e Φ`;
  `S.twp E e Φ` at what is known, `S.twpAt S.known E e Φ`, which is `S.theory.twp E e Φ`.
So every rule of the level applies to the words with no conversion, and what such a rule leaves
in a goal prints as the notation of the signature (`HeapLang/Sig/Notation.lean`,
`HeapLang/Sig/Printing.lean`). A call claim of `G` runs at `G` (`Sig.known_wp`), at every `G`;
what is known closes its calls, so adequacy holds at what is known (`Sig.wp_adequacy`). The
knowledges at which a specification is used are generated (`Sig.Generated`): what is known, and
the knowledges of the introduction of a claim. The theory's own weakest preconditions are against
no call (`S.theory.wp`); a weakest precondition against another call specification is the
level's, `S.level.gwpAt G J r g E e Φ`, the general program logic. The bound of every signature
contains `ω`, so every finite rank (`RankIn.of_omega`): a library at a variable signature writes no
hypothesis on a finite rank.

A program proved at a variable signature and closed at `heapSig`: `Examples/Sig/Par.lean`; a
signature with each kind of extension: `Examples/Sig/Extended.lean`; a user's node, step by step:
`Examples/RecursiveMailbox.lean`.

The formulas, the level, the theory and the masked update do not depend on the language; the
signature is stated here, at HeapLang, because its asks contain the calls of HeapLang and its base
the heap.

## Main statements
`Sig`, `heapSig`, `Sig.level`, `Sig.theory`, `Sig.gwpAt`, `Sig.wp`, `Sig.Generated`,
`Sig.algebra` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open Ordinals Ordinals.Ordinal
open Formula

/-! ## The construction

The whole of a signature is defined from its extension, so that there is no signature without the
core:
- the base, `S.Base`: the heap and the user's first-order resources;
- the nodes, `S.nodes`: the handles of invariants and the connectives over the standard type
  codes (`Sig.stdNodes`), and the user's;
- the asks, `S.asks`: the calls of HeapLang, the total calls and the stored updates
  (`Sig.stdAsks`), and the user's;
- the ghost constructor, `S.GF`: the invariants and the saved propositions over the formulas
  (`Sig.StdGF`), and the user's, composed by `GProd`;
- the level, `S.level`: the ground level of the standard algebras and the user's;
- the theory, `S.theory`: the calls against no call specification, the total calls, the stored
  updates, and the user's validities.

Each is a definition of the extension (`Sig.BaseOf`, `Sig.nodesOf`, `Sig.asksOf`, `Sig.GFOf`,
`Sig.levelOf`, `Sig.theoryOf`) applied to the fields, and every part of the core is an instance
about that definition, stated once. Instance search does not unfold a definition, so it finds the
core at a variable signature with no binder, the user's memberships and installations at a
concrete one from those of the extension (`Sig.BaseOf.component`, `Sig.GFOf.ghostIn`,
`Sig.nodesOf_fragmentIn`, `Sig.levelOf_algebraIn`, `Sig.theoryOf_validityIn`), and the algebras of
the base and of the ghost constructor in one step (`Sig.BaseOf.instUCMRA`, `Sig.GFOf.instUCMRA`),
with no sum and no product taken apart in a goal. -/

namespace Sig

/-! ### The standard core -/

/-- The elements of the standard type codes of the connectives: `Ty.El` at the type codes with
no operation of their own (`TyOps.none`), the argument the connectives of a signature take
(`Connectives S.level El`). -/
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

/-! ### The whole, as a definition of the extension -/

/-- The base of a signature whose own first-order resources are `Res`: the heap and `Res`. -/
def BaseOf (Res : Type) : Type := HeapBase Res

section Base
variable {Res : Type} [UCMRA Res]

/-- The algebra of the base, found in one step: the type of every proposition mentions it, and
the product it stands for would be taken apart, down to the algebra of the heap, by every search
for an order or an algebra of the propositions. -/
instance BaseOf.instUCMRA : UCMRA (BaseOf Res) := by
  unfold BaseOf; infer_instance

/-- The base has the heap. -/
instance BaseOf.heapIn : HeapIn Loc (Option Val) (BaseOf Res) := by
  unfold BaseOf; infer_instance

/-- A component of the user's first-order resources is one of the base. -/
instance BaseOf.component {A : Type} [UCMRA A] [Component A Res] : Component A (BaseOf Res) :=
  Component.right (B₁ := HeapCam Loc (Option Val))

end Base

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

/-- The algebra of the ghost constructor, found in one step: the type of every carrier mentions
it. -/
instance GFOf.instUCMRA (X : Type 1) : UCMRA (GFOf N Q F X) := by
  unfold GFOf; infer_instance

/-- The ghost constructor holds the invariants of the formulas. -/
instance GFOf.invIn : InvIn (GFOf N Q F) (Form (nodesOf N) (asksOf Q)) := by
  unfold GFOf; infer_instance

/-- The ghost constructor holds the saved propositions of the formulas. -/
instance GFOf.ghostIn_saved :
    GhostIn (GNamed (Over (Form (nodesOf N) (asksOf Q)) SavedF)) (GFOf N Q F) := by
  unfold GFOf; infer_instance

/-- A component of the user's ghost constructor is one of the whole. -/
instance GFOf.ghostIn {F' : Type 1 → Type 1} [∀ X, UCMRA (F' X)] [GhostIn F' F] :
    GhostIn F' (GFOf N Q F) :=
  fun X => Component.right (A := F' X) (B₁ := StdGF (Form (nodesOf N) (asksOf Q)) X)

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
    (algs : Algebras (nodesOf N) (asksOf Q) (BaseOf Res) (GFOf N Q F) r N) :
    Level (nodesOf N) (asksOf Q) (BaseOf Res) (GFOf N Q F) r :=
  Level.ground ((stdAlgebras r).sum algs)

/-- The theory of a signature: the standard validities and the user's, `vals`. -/
def theoryOf (Res : Type) [UCMRA Res] (F : Type 1 → Type 1) [∀ X, UCMRA (F X)]
    (N Q : Signature.{1}) (r : Ordinal.{0})
    (algs : Algebras (nodesOf N) (asksOf Q) (BaseOf Res) (GFOf N Q F) r N)
    (vals : Validities (levelOf Res F N Q r algs) Q) : Theory (levelOf Res F N Q r algs) :=
  ((stdValidities (levelOf Res F N Q r algs)).sum vals).theory

section Whole
variable {Res : Type} [UCMRA Res] {F : Type 1 → Type 1} [∀ X, UCMRA (F X)] {N Q : Signature.{1}}
  {r : Ordinal.{0}} {algs : Algebras (nodesOf N) (asksOf Q) (BaseOf Res) (GFOf N Q F) r N}

/-- The handles are installed at the level. -/
instance levelOf_handles : Handles (levelOf Res F N Q r algs) :=
  ⟨rfl⟩

/-- The connectives over the standard type codes are installed at the level. -/
instance levelOf_connectives : Connectives (levelOf Res F N Q r algs) El :=
  ⟨⟨rfl⟩⟩

/-- An algebra of the user's is installed at the level. -/
instance levelOf_algebraIn {F' : Fragment.{1}} [FragmentIn F' N]
    {alg : Algebra (nodesOf N) (asksOf Q) (BaseOf Res) (GFOf N Q F) r F'}
    [h : AlgebraOf algs alg] : AlgebraIn (levelOf Res F N Q r algs) alg :=
  ⟨h.agrees⟩

variable {vals : Validities (levelOf Res F N Q r algs) Q}

/-- The calls of HeapLang are installed in the theory, against no call specification. -/
instance theoryOf_calls :
    Calls (theoryOf Res F N Q r algs vals) (∅ : CallSpec (BaseOf Res) (GFOf N Q F) Exp Val) :=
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
  ExtRes : Type
  /-- Their algebra. -/
  [instUCMRAExtRes : UCMRA ExtRes]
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
  extAlgebras : Algebras (Sig.nodesOf extNodes) (Sig.asksOf extAsks) (Sig.BaseOf ExtRes)
    (Sig.GFOf extNodes extAsks ExtGF) rank extNodes
  /-- The validities of the asks beside the standard ones. -/
  extValidities : Validities (Sig.levelOf ExtRes ExtGF extNodes extAsks rank extAlgebras) extAsks
  /-- They preserve fitting. -/
  [extValidities_preservesFits : extValidities.PreservesFitsAll]

attribute [instance] Sig.instUCMRAExtRes Sig.instUCMRAExtGF Sig.omega_le
  Sig.extValidities_preservesFits

namespace Sig
variable (S : Sig)

/-! ## The whole of a signature -/

/-- The nodes: the standard ones and the user's. -/
abbrev nodes : Signature.{1} := nodesOf S.extNodes

/-- The asks: the standard ones and the user's. -/
abbrev asks : Signature.{1} := asksOf S.extAsks

/-- The base: the heap and the user's first-order resources. -/
abbrev Base : Type := BaseOf S.ExtRes

/-- The ghost constructor: the standard one and the user's. -/
abbrev GF : Type 1 → Type 1 := GFOf S.extNodes S.extAsks S.ExtGF

/-- The level of the rank of the signature. -/
abbrev level : Level S.nodes S.asks S.Base S.GF S.rank :=
  levelOf S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank S.extAlgebras

/-- The theory. -/
abbrev theory : Theory S.level :=
  theoryOf S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank S.extAlgebras S.extValidities

/-! ## The words -/

/-- The propositions. -/
abbrev iProp : Type 1 := NoStepIndex.iProp S.Base S.GF

/-- The propositions are affine, found in one step: the proof mode asks it at every hypothesis it
drops (`QuickAbsorbing`), and it is found otherwise from the order of the worlds, through the
algebras of the base and of the ghost constructor. -/
instance instBIAffine : BIAffine S.iProp :=
  inferInstance

/-- The claims: those of the level. -/
abbrev Claim : Type 1 := S.level.Claim

/-- The knowledges: those of the level, a proposition at each claim. -/
abbrev Know : Type 1 := S.level.Know

/-- The codes. -/
abbrev Code : Type 1 := Formula.Code S.level

/-- The bound, `.rank (Rank.succ S.rank)`: it contains the rank of the signature, so `ω` and
every finite rank. -/
abbrev bound : Bound Ordinal.{0} := S.level.bound

/-- What is known: the one knowledge of the theory. -/
abbrev known : S.Know := S.theory.known

/-- The knowledge `G` is generated by the theory: what is known, or a knowledge at which an
introduction rule asks a claim to be valid (`Sig.known_intro_pure_step`). Every knowledge at
which a specification is used is generated, and what is known is in each of them
(`Sig.known_le`), so a specification that brings a known claim to its knowledge asks
`[S.Generated G]`; the introduction rules give the instance (`fun G _ => …`). Its one instance is
at what is known (`Sig.generated_known`). -/
class Generated (G : S.Know) : Prop where
  /-- The knowledge is generated by the validity of the theory. -/
  generated : S.theory.Generated G

/-- What is known is generated. The knowledge is not indexed (`no_index`): at a signature written
out, as `heapSig`, what is known reduces to the fields of the signature, which an index taken at
a variable signature would not match. -/
instance generated_known : S.Generated (no_index S.known) :=
  ⟨S.theory.generated_known⟩

/-- The masked update at the knowledge `G`: that of the level. -/
abbrev fupdAt (G : S.Know) (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.level.fupdAt G E₁ E₂ P

/-- The masked update at what is known. -/
abbrev fupd (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.fupdAt S.known E₁ E₂ P

/-- The calls at the knowledge `G`: the runs of the call claims that `G` holds, the licence of `G`
(`callsRelative` at no ambient call). The weakest precondition at `G` is against them; a user
neither writes nor reads them. -/
abbrev callsAt (G : S.Know) : CallSpec S.Base S.GF Exp Val :=
  callsRelative S.level ∅ G

/-- The weakest precondition at the knowledge `G`, against the calls at `G`, with the coinduction
hypotheses `r`, usable at once, and `g`, usable after a step: that of the level. -/
abbrev gwpAt (G : S.Know) (r g : Conf S.Base S.GF Exp Val → S.iProp) (E : NSet Name) (e : Exp)
    (Φ : Val → S.iProp) : S.iProp :=
  S.level.gwpAt G (S.callsAt G) r g E e Φ

/-- The weakest precondition at the knowledge `G`, at no hypothesis of coinduction. -/
abbrev wpAt (G : S.Know) (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.gwpAt G noHyp noHyp E e Φ

/-- The weakest precondition at what is known. -/
abbrev wp (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.wpAt S.known E e Φ

/-- The total weakest precondition at the knowledge `G`: that of the level. -/
abbrev twpAt (G : S.Know) (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.level.twpAt G E e Φ

/-- The total weakest precondition at what is known: that of the theory, `S.theory.twp`. -/
abbrev twp (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.twpAt S.known E e Φ

/-! ## A node of the user's -/

/-- The algebra of the node fragment `F` at the signature `S`: the one that the library of `F`
declares (`AlgebraFor`), at the nodes, the asks, the base, the ghost constructor and the rank of
`S`. A library of a node asks its membership and the installation of its algebra,
`[FragmentIn F S.nodes] [AlgebraIn S.level (S.algebra F)]`, and builds its codes over it,
`Code.node (S.algebra F) o p`; at a signature that names the node, `heapSig (extNodes := .single
F)`, both are found. -/
abbrev algebra (F : Fragment.{1}) {alg : Algebra S.nodes S.asks S.Base S.GF S.rank F}
    [AlgebraFor F S.nodes S.asks S.Base S.GF S.rank alg] :
    Algebra S.nodes S.asks S.Base S.GF S.rank F :=
  alg

end Sig

end NoStepIndex

end
