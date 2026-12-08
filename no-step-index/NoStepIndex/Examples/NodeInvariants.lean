import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Adequacy
import NoStepIndex.Program.HeapLang

/-! # Node invariants: recursive invariant-protected data at one rank

A linked structure of HeapLang cells `l ↦ (payload, next)`, each protected by its own invariant
that holds the invariant handle of its successor, with every invariant at the same rank `r` and
no later anywhere. The successor may be the node itself or any earlier node: the invariants form
cycles.

* The application label `NodeLabel.node l φ` names the node at `l` with the payload predicate
  `φ` (a function into the raw predicates of rank `r`). Its interpretation
  `NodeLabel.interp N r` holds the cell, the lift of `φ v` for the payload `v`, and for a
  successor `SOME #l'` the handle `invU N r (node l' φ)`: an invariant of the same rank `r`. The
  interpretation has rank `Rank.succ r` (found by instance search), so it is `Stratified`.
* The client form is `isNode N l Φ`, for any payload predicate `Φ : Val → NProp I G` of rank `r`
  (`HasRank (Φ v) r`): it is persistent, has rank `Rank.succ r`, and its accessor `isNode_acc`
  yields the body `nodeBody N l Φ`, with `Φ v` itself (`lift_repr`), and no later.
* The operations hold for every such `Φ`: loading a node (`wp_node_load`, `wp_getNext`,
  `wp_getPayload`), storing into it (`wp_node_store`, `wp_setPayload`). Each opens the
  invariant around one atomic heap access.
* `traverse_spec`: `traverse` walks the successors until `NONE`; its partial correctness is
  proved by parameterized coinduction (`wp_pcoind`, `pwp` of `NoStepIndex/Program/WeakestPre.lean`),
  with no measure and no Löb induction: the coinduction hypothesis is the body of `traverse` at
  any node, and is reached again after the recursive call.
* `knot_spec`: tying the knot. Two nodes `a` and `b` are allocated, `b` pointing to `a`; the two
  invariants are allocated (`chain_alloc`), then storing `SOME b` into `a` makes the two
  invariants of rank `r` refer to each other, and `traverse` from `a` runs for ever.
  `knot_safe` is the closed-world statement (`wp_adequacy`): from the empty heap, no thread is
  ever stuck.
* `knotPar_spec` and `knotPar_safe`: the same with two threads (`fork`), each replacing the
  payload of one node and traversing the cycle.
* `not_forall_succ_rank_le`, `not_succ_le_and_succ_le`: why native storage (`invP`) cannot tie
  the knot. The handle of a native invariant has the successor of the rank of its body, so a
  node whose body holds the handle of its successor has a rank above that of the successor; no
  rank assignment does this along a cycle. -/

noncomputable section

namespace NoStepIndex
namespace NodeInvariants
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The label functor and its interpretation -/

/-- The application labels of node invariants, carrying data of type `X` (at rank `r`, the raw
predicates `Carrier B NodeLabel r` of rank `r`): the node at the location `l` whose payloads
satisfy `φ`. -/
inductive NodeLabel (X : Type) : Type where
  /-- The node at `l`, with the payload predicate `φ`. -/
  | node (l : Loc) (φ : Val → X)

/-- The base algebra: the heap of HeapLang, next to further ghost state `G`. -/
abbrev NBase (G : Type) : Type := HeapCam Loc (Option Val) × G

/-- The propositions of the heap model with node labels. -/
abbrev NProp (I G : Type) [Rank I] [UCMRA G] : Type := IProp I (NBase G) NodeLabel

/-- The empty successor `NONE`. -/
abbrev noneV : Val := hl_val(none())

/-- The successor `SOME #l'`. -/
abbrev someV (l' : Loc) : Val := hl_val(some(#l'))

variable {I : Type} [Rank I] {G : Type} [UCMRA G]

/-- The interpretation of the node labels of rank `r`, for the namespace `N`: the node at `l`
holds a payload `v` satisfying the lift of `φ v` and a successor that is `NONE` or `SOME #l'`
for a node `l'` with the same payload predicate, of which it holds the invariant handle (an
invariant of the same rank `r`). It is not recursive: the successor's invariant is a handle
(a registry tag), not an interpretation. -/
def NodeLabel.interp (N : Name → Prop) (r : I) :
    NodeLabel (Carrier (NBase G) NodeLabel r) → NProp I G
  | .node l φ => iprop(∃ v nxt : Val, l ↦ hl_val((&v, &nxt)) ∗ lift r (φ v) ∗
      (⌜nxt = noneV⌝ ∨ ∃ l' : Loc, ⌜nxt = someV l'⌝ ∗ invU N r (.node l' φ)))

/-- The interpretation of a node label of rank `r` has rank `Rank.succ r`, found by instance
search: the successor's handle is an invariant of rank `r`, observed first at `Rank.succ r`. -/
instance NodeLabel.hasRank_interp (N : Name → Prop) (r : I)
    (u : NodeLabel (Carrier (NBase G) NodeLabel r)) :
    HasRank (NodeLabel.interp N r u : NProp I G) (Rank.succ r) := by
  cases u with
  | node l φ => unfold NodeLabel.interp; exact inferInstance

/-- The interpretation is stratified: a node label of rank `r` is interpreted at
`Rank.succ r`, as `Stratified` permits, although its interpretation mentions an invariant of
the same rank `r`. -/
instance NodeLabel.stratified_interp (N : Name → Prop) :
    Stratified (NodeLabel.interp (I := I) (G := G) N) :=
  ⟨fun _ _ => HasRank.fits⟩

/-! ## The client-facing form -/

section Client

variable {N : Name → Prop} {r : I} {Φ : Val → NProp I G} [hΦ : ∀ v, HasRank (Φ v) r]

variable (N) in
/-- The node at `l` with payloads satisfying `Φ`: the invariant of the label carrying the
representatives of the `Φ v` at their rank `r`, in the namespace `N` of rank `r`. -/
def isNode (l : Loc) (Φ : Val → NProp I G) {r : I} [∀ v, HasRank (Φ v) r] : NProp I G :=
  invU N r (.node l fun v => repr r (Φ v))

variable (N) in
/-- A successor value of a node with payloads satisfying `Φ`: `NONE`, or `SOME #l'` for a node
`l'` with the same payloads. (Reducible, so that the proof mode sees the disjunction.) -/
abbrev isNext (nxt : Val) (Φ : Val → NProp I G) {r : I} [∀ v, HasRank (Φ v) r] : NProp I G :=
  iprop(⌜nxt = noneV⌝ ∨ ∃ l' : Loc, ⌜nxt = someV l'⌝ ∗ isNode N l' Φ)

variable (N) in
/-- The body of the node at `l`: the cell holds a payload satisfying `Φ` and a successor. -/
abbrev nodeBody (l : Loc) (Φ : Val → NProp I G) {r : I} [∀ v, HasRank (Φ v) r] : NProp I G :=
  iprop(∃ v nxt : Val, l ↦ hl_val((&v, &nxt)) ∗ Φ v ∗ isNext N nxt Φ)

/-- The handle of a node is persistent. -/
instance isNode_persistent {l : Loc} : Persistent (isNode N l Φ) := by
  unfold isNode; infer_instance

/-- A successor value is persistent. -/
instance isNext_persistent {nxt : Val} : Persistent (isNext N nxt Φ) := inferInstance

/-- The handle of a node with payloads of rank `r` has rank `Rank.succ r`. -/
instance HasRank.isNode {l : Loc} {t : I} [RankEq (Rank.succ r) t] :
    HasRank (NodeInvariants.isNode N l Φ) t := by
  unfold NodeInvariants.isNode; exact inferInstance

/-- The interpretation of the label of a node is its body: the stored representatives of the
payloads are the payloads themselves (`lift_repr`), and the successor's handle is `isNode`. -/
theorem interp_node (l : Loc) :
    NodeLabel.interp N r (.node l fun v => repr r (Φ v)) = nodeBody N l Φ := by
  simp only [NodeLabel.interp, lift_repr (hΦ _).fits]
  rfl

variable {S E : NSet (IName I)} {l : Loc}

/-- Allocation of a node from its body, for a namespace `N` with infinitely many names, over a
domain `S` containing the names of rank `r` in `N`, at any mask. -/
theorem isNode_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hS : NSet.Subset (nspace r N) S) :
    nodeBody N l Φ ⊢ fupd S (dec (NodeLabel.interp N)) E E (isNode N l Φ) := by
  rw [← interp_node]
  exact invU_alloc _ hN hS

/-- The accessor of a node: opening its invariant yields its body (no later), and closing needs
the body back. -/
theorem isNode_acc (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    isNode N l Φ ⊢ fupd S (dec (NodeLabel.interp N)) E (NSet.diff E (nspace r N))
      iprop(nodeBody N l Φ ∗ (nodeBody N l Φ -∗
        fupd S (dec (NodeLabel.interp N)) (NSet.diff E (nspace r N)) E emp)) := by
  rw [← interp_node]
  exact invU_acc _ hS hE

end Client

/-! ## Operations -/

/-- Read the successor of a node. -/
def getNextV : Val := hl_val(λ l, snd(!l))

/-- Read the payload of a node. -/
def getPayloadV : Val := hl_val(λ l, fst(!l))

/-- Replace the payload of a node by `w`, keeping its successor. -/
def setPayloadV : Val := hl_val(λ l w, l ← (w, snd(!l)))

section
-- The body of `traverse` mentions the variables `f` and `l` bound by `traverseV`.
set_option linter.heapLang.freeVars false

/-- The body of `traverse`, with the function and its argument as the variables `f` and `l`. -/
def traverseBody : Exp := hl(match snd(!l) with | injl(_) => #() | injr(n) => f n)

end

/-- Walk the successors of a node until `NONE`. -/
def traverseV : Val := hl_val(rec f l := &traverseBody)

section Operations

variable {N : Name → Prop} {r : I} {Φ : Val → NProp I G} [hΦ : ∀ v, HasRank (Φ v) r]
  {S E : NSet (IName I)} {l : Loc}

variable (N) in
/-- The decoder of the node labels in the namespace `N`. -/
abbrev nodeDec : Label I (NBase G) NodeLabel → NProp I G := dec (NodeLabel.interp N)

/-- Load a node: the payload `v`, through a client-supplied view `Q v` of `Φ v` (the node keeps
`Φ v`), and the successor `nxt` with its persistent handle. -/
theorem wp_node_load {Q Ψ : Val → NProp I G} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    ⊢ isNode N l Φ -∗ (∀ v, Φ v -∗ Φ v ∗ Q v) -∗
      (∀ v nxt, Q v -∗ isNext N nxt Φ -∗ Ψ hl_val((&v, &nxt))) -∗
      wp S (nodeDec N) E hl(!#l) Ψ := by
  iintro #H Hview HΨ
  imod isNode_acc hS hE $$ H with ⟨⟨%v, %nxt, Hl, HΦ, #Hn⟩, Hclose⟩
  iapply wp_load $$ Hl
  iintro Hl
  icases Hview $$ HΦ with ⟨HΦ, HQ⟩
  imod Hclose $$ [Hl HΦ]
  · iexists v, nxt
    isplitl [Hl]
    · iexact Hl
    isplitl [HΦ]
    · iexact HΦ
    · iexact Hn
  imodintro
  iapply HΨ $$ HQ Hn

/-- Read the successor of a node: it comes with its persistent handle. -/
theorem wp_getNext {Ψ : Val → NProp I G} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    ⊢ isNode N l Φ -∗ (∀ nxt, isNext N nxt Φ -∗ Ψ nxt) -∗
      wp S (nodeDec N) E hl(v(&getNextV) #l) Ψ := by
  iintro #H HΨ
  hl_rec
  hl_bind
  iapply wp_node_load (Q := fun _ => iprop(emp)) hS hE $$ H
  · iintro %v HΦ
    isplitl [HΦ]
    · iexact HΦ
    · iempintro
  · iintro %v %nxt - #Hn
    hl_pures
    hl_value
    iapply HΨ $$ Hn

/-- Read the payload of a node, for persistent payloads: the payload comes with `Φ v`. -/
theorem wp_getPayload {Ψ : Val → NProp I G} [∀ v, Persistent (Φ v)]
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    ⊢ isNode N l Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ wp S (nodeDec N) E hl(v(&getPayloadV) #l) Ψ := by
  iintro #H HΨ
  hl_rec
  hl_bind
  iapply wp_node_load (Q := Φ) hS hE $$ H
  · iintro %v #HΦ
    isplitl []
    · iexact HΦ
    · iexact HΦ
  · iintro %v %nxt HΦ -
    hl_pures
    hl_value
    iapply HΨ $$ HΦ

/-- Store a payload `w` and a successor `nxt` into a node, given `Φ w` and the successor's
handle. The payload that was in the node is returned, with its `Φ`. -/
theorem wp_node_store {w nxt : Val} {Ψ : Val → NProp I G} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    ⊢ isNode N l Φ -∗ Φ w -∗ isNext N nxt Φ -∗ (∀ v, Φ v -∗ Ψ hl_val(#())) -∗
      wp S (nodeDec N) E hl(#l ← v((&w, &nxt))) Ψ := by
  iintro #H HΦw #Hn HΨ
  imod isNode_acc hS hE $$ H with ⟨⟨%v, %nxt', Hl, HΦ, -⟩, Hclose⟩
  iapply wp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl HΦw]
  · iexists w, nxt
    isplitl [Hl]
    · iexact Hl
    isplitl [HΦw]
    · iexact HΦw
    · iexact Hn
  imodintro
  iapply HΨ $$ HΦ

/-- Replace the payload of a node by `w`, given `Φ w`; the successor read is written back with
its handle. The payload replaced is returned, with its `Φ`. -/
theorem wp_setPayload {w : Val} {Ψ : Val → NProp I G} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    ⊢ isNode N l Φ -∗ Φ w -∗ (∀ v, Φ v -∗ Ψ hl_val(#())) -∗
      wp S (nodeDec N) E hl(v(&setPayloadV) #l v(&w)) Ψ := by
  iintro #H HΦw HΨ
  hl_rec
  hl_pures
  hl_bind
  iapply wp_node_load (Q := fun _ => iprop(emp)) hS hE $$ H
  · iintro %v HΦ
    isplitl [HΦ]
    · iexact HΦ
    · iempintro
  · iintro %v %nxt - #Hn
    hl_pures
    iapply wp_node_store hS hE $$ H HΦw Hn HΨ

end Operations

/-! ## Traversal, by coinduction -/

section Traverse

variable {N : Name → Prop} {r : I} {Φ : Val → NProp I G} [hΦ : ∀ v, HasRank (Φ v) r]
  {S E : NSet (IName I)} {l : Loc}

variable (N E Φ) in
/-- The coinduction hypothesis of `traverse`: the configurations at the body of `traverse` at a
node with payloads satisfying `Φ`, at the mask `E`, with the postcondition `True`. -/
abbrev traverseHyp : NSet (IName I) × Exp × (Val → NProp I G) → NProp I G := fun a =>
  iprop(∃ l : Loc, ⌜a = (E, (traverseBody.subst (.named "f") traverseV).subst (.named "l")
    hl_val(#l), fun _ => iprop(True))⌝ ∗ isNode N l Φ)

/-- The body of `traverse` at a node reaches the body of `traverse` at the successor, or
returns: the coinduction hypothesis is reached after a step. -/
theorem traverseHyp_pwp (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E)
    (a : NSet (IName I) × Exp × (Val → NProp I G)) :
    traverseHyp N Φ E a ⊢ pwp S (nodeDec N) (traverseHyp N Φ E) a.1 a.2.1 a.2.2 := by
  iintro ⟨%l, %ha, #H⟩
  subst ha
  dsimp only [traverseBody]
  hl_norm
  hl_bind
  iapply wp_node_load (Q := fun _ => iprop(emp)) hS hE $$ H
  · iintro %v HΦ
    isplitl [HΦ]
    · iexact HΦ
    · iempintro
  · iintro %v %nxt - #Hn
    icases Hn with (%hn | ⟨%l', %hn, #H'⟩)
    · subst hn
      hl_pures
      hl_value
      itrivial
    · subst hn
      hl_pures
      iapply pwp_rec_reshape_coind (by rfl)
      iexists l'
      isplitr
      · ipureintro; rfl
      · iexact H'

/-- `traverse` from a node is safe: it walks the successors until `NONE`, and may run for ever
on a cyclic or unbounded list. Partial correctness by coinduction (`wp_pcoind`), with no
measure and no later. -/
theorem traverse_spec (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    isNode N l Φ ⊢ wp S (nodeDec N) E hl(v(&traverseV) #l) (fun _ => iprop(True)) := by
  iintro #H
  iapply wp_rec_reshape (by rfl)
  iapply wp_pcoind (traverseHyp_pwp hS hE)
  iexists l
  isplitr
  · ipureintro; rfl
  · iexact H

end Traverse

/-! ## Tying the knot -/

/-- Tie the knot: allocate `a` holding `(w₁, NONE)` and `b` holding `(w₂, SOME a)`, store
`(w₃, SOME b)` into `a`, and traverse from `a`, which runs for ever around the cycle. -/
def knot (w₁ w₂ w₃ : Val) : Exp :=
  hl(let a := ref((v(&w₁), none())); let b := ref((v(&w₂), some(a)));
    a ← (v(&w₃), some(b)); v(&traverseV) a)

section Knot

variable {N : Name → Prop} {r : I} {Φ : Val → NProp I G} [hΦ : ∀ v, HasRank (Φ v) r]
  {S E : NSet (IName I)}

/-- The invariants of the two nodes: first that of `a`, whose successor is `NONE`, then that of
`b`, whose successor is `a` and which holds the handle of `a`. -/
theorem chain_alloc {a b : Loc} {w₁ w₂ : Val} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hS : NSet.Subset (nspace r N) S) :
    a ↦ hl_val((&w₁, &noneV)) ∗ Φ w₁ ∗ b ↦ hl_val((&w₂, &(someV a))) ∗ Φ w₂ ⊢
      fupd S (nodeDec N) E E iprop(isNode N a Φ ∗ isNode N b Φ) := by
  iintro ⟨Ha, H₁, Hb, H₂⟩
  imod isNode_alloc (l := a) (Φ := Φ) (E := E) hN hS $$ [Ha H₁] with #Ha'
  · iexists w₁, noneV
    isplitl [Ha]
    · iexact Ha
    isplitl [H₁]
    · iexact H₁
    · ileft
      ipureintro
      rfl
  imod isNode_alloc (l := b) (Φ := Φ) (E := E) hN hS $$ [Hb H₂] with #Hb'
  · iexists w₂, someV a
    isplitl [Hb]
    · iexact Hb
    isplitl [H₂]
    · iexact H₂
    · iright
      iexists a
      isplitr
      · ipureintro; rfl
      · iexact Ha'
  imodintro
  isplitl []
  · iexact Ha'
  · iexact Hb'

/-- The knot is safe for any payload predicate `Φ` and payloads satisfying it. After the two
allocations, the invariant of `a` is allocated (its successor is `NONE`), then that of `b` (its
successor is `a`, whose handle it holds); the store into `a`, of `SOME b` with the handle of
`b`, then makes the two invariants, of the same rank `r`, refer to each other. -/
theorem knot_spec {w₁ w₂ w₃ : Val} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    Φ w₁ ∗ Φ w₂ ∗ Φ w₃ ⊢ wp S (nodeDec N) E (knot w₁ w₂ w₃) (fun _ => iprop(True)) := by
  iintro ⟨H₁, H₂, H₃⟩
  unfold knot
  hl_pures
  hl_bind
  iapply wp_alloc
  iintro %a Ha
  hl_pures
  hl_bind
  iapply wp_alloc
  iintro %b Hb
  imod chain_alloc hN hS $$ [Ha H₁ Hb H₂] with ⟨#Ha, #Hb⟩
  · isplitl [Ha]
    · iexact Ha
    isplitl [H₁]
    · iexact H₁
    isplitl [Hb]
    · iexact Hb
    · iexact H₂
  hl_pures
  hl_bind
  iapply wp_node_store hS hE $$ Ha H₃
  · iright
    iexists b
    isplitr
    · ipureintro; rfl
    · iexact Hb
  · iintro %v -
    hl_pures
    iapply traverse_spec hS hE $$ Ha

end Knot

/-! ## Two threads on the cycle -/

/-- Tie the knot, then fork a thread that replaces the payload of `a` by `w₄` and traverses
from `a`, while the main thread replaces the payload of `b` by `w₅` and traverses from `b`. -/
def knotPar (w₁ w₂ w₃ w₄ w₅ : Val) : Exp :=
  hl(let a := ref((v(&w₁), none())); let b := ref((v(&w₂), some(a)));
    a ← (v(&w₃), some(b));
    fork(v(&setPayloadV) a v(&w₄); v(&traverseV) a);
    v(&setPayloadV) b v(&w₅); v(&traverseV) b)

section Par

variable {N : Name → Prop} {r : I} {Φ : Val → NProp I G} [hΦ : ∀ v, HasRank (Φ v) r]
  {S E : NSet (IName I)}

/-- The two threads are safe: each opens the invariants of the nodes around its atomic
accesses, so the payload updates and the traversals interleave freely. The forked thread runs
at the mask `S`, which contains the names of the nodes. -/
theorem knotPar_spec {w₁ w₂ w₃ w₄ w₅ : Val} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    Φ w₁ ∗ Φ w₂ ∗ Φ w₃ ∗ Φ w₄ ∗ Φ w₅ ⊢
      wp S (nodeDec N) E (knotPar w₁ w₂ w₃ w₄ w₅) (fun _ => iprop(True)) := by
  iintro ⟨H₁, H₂, H₃, H₄, H₅⟩
  unfold knotPar
  hl_pures
  hl_bind
  iapply wp_alloc
  iintro %a Ha
  hl_pures
  hl_bind
  iapply wp_alloc
  iintro %b Hb
  imod chain_alloc hN hS $$ [Ha H₁ Hb H₂] with ⟨#Ha, #Hb⟩
  · isplitl [Ha]
    · iexact Ha
    isplitl [H₁]
    · iexact H₁
    isplitl [Hb]
    · iexact Hb
    · iexact H₂
  hl_pures
  hl_bind
  iapply wp_node_store hS hE $$ Ha H₃
  · iright
    iexists b
    isplitr
    · ipureintro; rfl
    · iexact Hb
  iintro %v -
  hl_pures
  hl_bind
  iapply wp_fork $$ [H₄]
  · -- the forked thread, at the mask `S`
    iapply wp_seq
    iapply wp_setPayload hS hS $$ Ha H₄
    iintro %v -
    iapply traverse_spec hS hS $$ Ha
  · -- the main thread
    hl_pures
    iapply wp_seq
    iapply wp_setPayload hS hE $$ Hb H₅
    iintro %v -
    iapply traverse_spec hS hE $$ Hb

end Par

/-! ## Why native storage cannot tie the knot

With native storage (`invP N P`), the invariant of a node would store its body `P` itself, at the
rank `r` found for `P`, and the handle has the rank `Rank.succ r` (`HasRank.invP`). The body of a
node holds the handle of its successor, so its rank is at least the successor of the rank of the
successor's body. Along a cycle (or along any successor function on the nodes) the ranks would
descend for ever, which well-foundedness forbids (`not_forall_succ_rank_le`); for the two nodes
of the knot, `not_succ_le_and_succ_le`.

The application label `node l φ` breaks the cycle: the body is decoded from the label at its
rank `r` (`NodeLabel.interp N r`, of rank `Rank.succ r`), and the handle of the successor,
`invU N r (node l' φ)`, is a label of the same rank `r`; what is stored is the payload
predicate `φ`, of rank `r`, not the body. -/

section Native

/-- The handle of a native invariant has the successor of the rank of its body. -/
example {B : Type} [UCMRA B] {U : Type → Type} {N : Name → Prop} {P : IProp I B U} {r : I}
    [HasRank P r] : HasRank (invP N P (r := r)) (Rank.succ r) := inferInstance

/-- No rank assignment `ρ` to the nodes of a successor function `next` makes the rank of every
node at least the successor of the rank of its successor: the ranks would descend for ever. -/
theorem not_forall_succ_rank_le {α : Type} (next : α → α) (ρ : α → I) (x : α) :
    ¬∀ y, Rank.succ (ρ (next y)) ≤ ρ y := by
  intro h
  have key : ∀ s : I, ∀ y, ρ y = s → False := fun s =>
    Rank.lt_wf.induction (C := fun s => ∀ y, ρ y = s → False) s fun _ ih y hy =>
      ih (ρ (next y)) (hy ▸ Rank.succ_le_iff.mp (h y)) (next y) rfl
  exact key _ x rfl

/-- No two ranks are each at least the successor of the other: the two nodes of the knot cannot
store each other's native handles. -/
theorem not_succ_le_and_succ_le (ra rb : I) : ¬(Rank.succ rb ≤ ra ∧ Rank.succ ra ≤ rb) :=
  fun ⟨h₁, h₂⟩ => not_forall_succ_rank_le (!·) (fun b => cond b ra rb) true fun
    | true => h₁
    | false => h₂

end Native

/-! ## The closed world -/

section Closed

/-- The payload predicate of the closed instance: the payload is an integer. -/
abbrev intPayload (v : Val) : NProp Nat Unit := iprop(⌜∃ n : Int, v = hl_val(#n)⌝)

/-- Every finite list of local names misses some name. -/
theorem exists_not_mem (l : List Name) : ∃ i, i ∉ l ∧ True := by
  refine ⟨l.foldr (· + ·) 0 + 1, fun h => ?_, trivial⟩
  have key : ∀ l : List Name, ∀ i ∈ l, i ≤ l.foldr (· + ·) 0 := by
    intro l
    induction l with
    | nil => exact fun _ h => nomatch h
    | cons j l ih =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih i hi) (Nat.le_add_left _ _)
  exact Nat.not_succ_le_self _ (key l _ h)

/-- The base of the initial world: the authority of the empty heap. -/
abbrev emptyBase : NBase Unit := (HeapCam.auth (heapOf default), unit)

/-- The closed-world statement: from the empty heap, no thread of the knot ever gets stuck
(`wp_adequacy`). The domain is the whole domain `NSet.univ`, the namespace all the local names,
and the nodes have the rank `0` found for `intPayload`. -/
theorem knot_safe (es' : List Exp) (σ' : State)
    (hsteps : ([knot hl_val(#1) hl_val(#2) hl_val(#3)], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  refine (wp_adequacy (S := NSet.univ) (d := nodeDec (I := Nat) (G := Unit) fun _ => True)
    (b := emptyBase) (φ := fun _ => True) ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ'
    hsteps).1
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply knot_spec (Φ := intPayload) exists_not_mem nspace_subset_univ nspace_subset_univ
    isplitr
    · ipureintro; exact ⟨1, rfl⟩
    isplitr
    · ipureintro; exact ⟨2, rfl⟩
    · ipureintro; exact ⟨3, rfl⟩

/-- The closed-world statement for the two threads: from the empty heap, however the threads
are interleaved, none of them ever gets stuck. -/
theorem knotPar_safe (es' : List Exp) (σ' : State)
    (hsteps : ([knotPar hl_val(#1) hl_val(#2) hl_val(#3) hl_val(#4) hl_val(#5)],
      (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  refine (wp_adequacy (S := NSet.univ) (d := nodeDec (I := Nat) (G := Unit) fun _ => True)
    (b := emptyBase) (φ := fun _ => True) ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ'
    hsteps).1
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply knotPar_spec (Φ := intPayload) exists_not_mem nspace_subset_univ
      nspace_subset_univ
    isplitr
    · ipureintro; exact ⟨1, rfl⟩
    isplitr
    · ipureintro; exact ⟨2, rfl⟩
    isplitr
    · ipureintro; exact ⟨3, rfl⟩
    isplitr
    · ipureintro; exact ⟨4, rfl⟩
    · ipureintro; exact ⟨5, rfl⟩

end Closed

end NodeInvariants
end NoStepIndex

end
