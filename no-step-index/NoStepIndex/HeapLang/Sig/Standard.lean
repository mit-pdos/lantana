module

public import NoStepIndex.HeapLang.Sig.Invariants

/-! # The standard signatures

`heapSig` is the signature of a user who adds nothing: the heap, the standard ghost constructor,
the standard nodes and asks, the rank `ω`. A user who adds something names it, and only it:
- first-order resources, `heapSig (Res := M)`: a library asks `[Component A S.Res]`, and finds
  `Component A S.Base` from it (`Component.right`);
- a ghost constructor, `heapSig (GF := F)`: a library asks `[GhostIn F' S.GF]`, found from
  `GhostIn F' F` (`Sig.GFOf.ghostIn`);
- nodes, `heapSig (nodes := .single mailboxes)`, and asks, `heapSig (asks := …)`: a library asks
  their membership and installation (`[FragmentIn mailboxes S.nodes] [Mailboxes S.level]`),
  found from the membership in the user's part (`Sig.nodesOf_fragmentIn`) and from the algebras
  and validities, which `heapSig` finds from the declarations of the libraries
  (`AlgebrasFor`, `ValiditiesFor`, `Model/Formula/Sum.lean`);
- a rank above `ω`, `heapSig (rank := r)`, with `RankLe ω r`.
A user whose algebras or validities no library declares builds the structure itself:
`{ Res := …, ExtGF := …, extNodes := …, extAsks := …, rank := ω, extAlgebras := …,
extValidities := … }`.

## Main statements
`heapSig` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris ORA
open Iris.HeapLang (Exp Val)
open Ordinals Ordinals.Ordinal
open Formula

/-- The standard signature with the user's first-order resources `Res`, ghost constructor `GF`,
nodes, asks and rank, each by default nothing (`Unit`, the constant unit constructor, no slot)
and `ω`: the algebras of the nodes and the validities of the asks are those that their libraries
declare, found by instance search. -/
abbrev heapSig (Res : Type := Unit) [UCMRA Res] (GF : Type 1 → Type 1 := fun _ => ULift Unit)
    [∀ X, UCMRA (GF X)] (nodes : Signature.{1} := Signature.none)
    (asks : Signature.{1} := Signature.none) (rank : Ordinal.{0} := ω) [RankLe ω rank]
    {algs : Algebras (Sig.nodesOf nodes) (Sig.asksOf asks) (HeapBase Res) (Sig.GFOf nodes asks GF)
      rank nodes}
    [AlgebrasFor nodes (Sig.nodesOf nodes) (Sig.asksOf asks) (HeapBase Res)
      (Sig.GFOf nodes asks GF) rank algs]
    {vals : Validities (Sig.levelOf Res GF nodes asks rank algs) asks}
    [ValiditiesFor asks (Sig.levelOf Res GF nodes asks rank algs) vals] [vals.PreservesFitsAll] :
    Sig :=
  ⟨Res, GF, nodes, asks, rank, algs, vals⟩

end NoStepIndex

end
