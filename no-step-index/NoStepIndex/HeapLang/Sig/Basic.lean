module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.Model.Formula.Updates
public import NoStepIndex.Model.Formula.Meaning
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.ProgramLogic.Formula.CallsAlone
public import NoStepIndex.ProgramLogic.Formula.TotalCalls

/-! # The signature of a HeapLang user, and its words

A signature `S : Sig` is what a user of HeapLang chooses once: what they add to the core of the
logic (first-order resources, a ghost constructor, nodes and asks with their algebras and
validities) and the rank of the formulas, at least `ω`. The whole (`S.Base`, `S.GF`, `S.nodes`,
`S.asks`, `S.level`, `S.theory`) is defined from that extension, so there is no signature without
the core. A user gets one from `heapSig` (`HeapLang/Sig/Standard.lean`); a library is stated at a
variable `{S : Sig}` and asks what it needs by membership (`[Component A S.Base]`,
`[GhostIn F S.GF]`, `[FragmentIn F S.nodes]`, …), which instance search proves at a concrete one.

The words a user writes (`S.iProp`, `S.Code`, `S.Know`, `S.known`, `S.fupdAt`, `S.gwpAt`, `S.wp`,
…) are abbreviations of the level's and the theory's words, so every rule of the level applies to
them with no conversion. The signature is stated at HeapLang because its asks hold HeapLang's calls
and its base the heap. See `docs/no-step-index-usage.md` §3.

## Main statements
`Sig`, `Sig.level`, `Sig.theory`, `Sig.gwpAt`, `Sig.wp`, `Sig.Generated` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val HeapF)
open Ordinals Ordinals.Ordinal
open Formula

/-! ## The construction

Each part of the whole is a definition of the extension (`Sig.BaseOf`, `Sig.levelOf`, …) and each
part of the core an instance about it, which instance search, unfolding no definition, finds at a
variable signature. -/

namespace Sig

/-! ### The standard core -/

/-- The elements of the standard type codes, those with no operation of their own (`TyOps.none`):
the argument of the connectives of a signature. -/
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

/-- Found in one step: the type of every proposition mentions it, and every search for an algebra
of the propositions would otherwise take the product apart down to the heap. -/
instance BaseOf.instUCMRA : UCMRA (BaseOf Res) := by
  unfold BaseOf; infer_instance

instance BaseOf.heapIn : HeapLangIn (BaseOf Res) := by
  unfold BaseOf; infer_instance

instance BaseOf.component {A : Type} [UCMRA A] [Component A Res] : Component A (BaseOf Res) :=
  Component.right (B₁ := HeapR Loc (Option Val) HeapF)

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

/-- Found in one step: the type of every carrier mentions it. -/
instance GFOf.instUCMRA (X : Type 1) : UCMRA (GFOf N Q F X) := by
  unfold GFOf; infer_instance

instance GFOf.invIn : InvIn (GFOf N Q F) (Form (nodesOf N) (asksOf Q)) := by
  unfold GFOf; infer_instance

instance GFOf.ghostIn_saved :
    GhostIn (GNamed (Over (Form (nodesOf N) (asksOf Q)) SavedF)) (GFOf N Q F) := by
  unfold GFOf; infer_instance

instance GFOf.ghostIn {F' : Type 1 → Type 1} [∀ X, UCMRA (F' X)] [GhostIn F' F] :
    GhostIn F' (GFOf N Q F) :=
  fun X => Component.right (A := F' X) (B₁ := StdGF (Form (nodesOf N) (asksOf Q)) X)

instance handles_fragmentIn : FragmentIn handles.{1} (nodesOf N) := by
  unfold nodesOf; infer_instance

instance connectives_fragmentIn : FragmentIn (connectives El) (nodesOf N) := by
  unfold nodesOf; infer_instance

instance nodesOf_fragmentIn {F' : Fragment.{1}} [h : FragmentIn F' N] :
    FragmentIn F' (nodesOf N) :=
  FragmentIn.right (h := h)

instance calls_fragmentIn : FragmentIn (calls Exp Val) (asksOf Q) := by
  unfold asksOf; infer_instance

instance totalCalls_fragmentIn : FragmentIn (totalCalls Exp Val) (asksOf Q) := by
  unfold asksOf; infer_instance

instance updates_fragmentIn : FragmentIn updates (asksOf Q) := by
  unfold asksOf; infer_instance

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
abbrev stdValidities {S A : Signature.{1}} {B : Type} [UCMRA B] [HeapLangIn B]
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

instance levelOf_handles : Handles (levelOf Res F N Q r algs) :=
  ⟨rfl⟩

instance levelOf_connectives : Connectives (levelOf Res F N Q r algs) El :=
  ⟨⟨rfl⟩⟩

instance levelOf_algebraIn {F' : Fragment.{1}} [FragmentIn F' N]
    {alg : Algebra (nodesOf N) (asksOf Q) (BaseOf Res) (GFOf N Q F) r F'}
    [h : AlgebraOf algs alg] : AlgebraIn (levelOf Res F N Q r algs) alg :=
  ⟨h.agrees⟩

variable {vals : Validities (levelOf Res F N Q r algs) Q}

instance theoryOf_calls :
    Calls (theoryOf Res F N Q r algs vals) (∅ : CallSpec (BaseOf Res) (GFOf N Q F) Exp Val) :=
  ⟨⟨rfl⟩⟩

instance theoryOf_totalCalls : TotalCalls (theoryOf Res F N Q r algs vals) Exp :=
  ⟨⟨rfl⟩⟩

instance theoryOf_updates : Updates (theoryOf Res F N Q r algs vals) :=
  ⟨rfl⟩

instance theoryOf_validityIn {F' : Fragment.{1}} [FragmentIn F' Q]
    {V : Validity (levelOf Res F N Q r algs) F'} [h : ValidityOf vals V] :
    ValidityIn (theoryOf Res F N Q r algs vals) V :=
  ⟨h.agrees⟩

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

/-- Found in one step: the proof mode asks it at every hypothesis it drops, and the search would
otherwise go through the algebras of the base and of the ghost constructor. -/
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
introduction rule asks a claim to be valid (`Sig.known_intro_pure_step`). What is known is in each
(`Sig.known_le`), so a specification that brings a known claim to its knowledge asks
`[S.Generated G]`. -/
class Generated (G : S.Know) : Prop where
  /-- The knowledge is generated by the validity of the theory. -/
  generated : S.theory.Generated G

/-- No index on the knowledge: at a signature written out, as `heapSig`, what is known reduces to
its fields, which an index taken at a variable signature would not match. -/
instance generated_known : S.Generated (no_index S.known) :=
  ⟨S.theory.generated_known⟩

/-- The masked update at the knowledge `G`: that of the level. -/
abbrev fupdAt (G : S.Know) (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.level.fupdAt G E₁ E₂ P

/-- The masked update at what is known. -/
abbrev fupd (E₁ E₂ : NSet Name) (P : S.iProp) : S.iProp :=
  S.fupdAt S.known E₁ E₂ P

/-- The calls at the knowledge `G`: the runs of the call claims that `G` holds, the licence of `G`.
The weakest precondition at `G` is against them. -/
abbrev callsAt (G : S.Know) : CallSpec S.Base S.GF Exp Val :=
  callsRelative S.level ∅ G

/-- The weakest precondition at the knowledge `G`, with the coinduction hypotheses `r`, usable at
once, and `g`, usable after a step. -/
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

/-- The total weakest precondition at what is known. -/
abbrev twp (E : NSet Name) (e : Exp) (Φ : Val → S.iProp) : S.iProp :=
  S.twpAt S.known E e Φ

end Sig

end NoStepIndex

end
