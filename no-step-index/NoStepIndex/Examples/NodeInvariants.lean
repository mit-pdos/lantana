import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Adequacy
import NoStepIndex.Program.HeapLang

/-! # Node invariants -/

noncomputable section

namespace NoStepIndex
namespace NodeInvariants
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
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

end NodeInvariants
end NoStepIndex

end
