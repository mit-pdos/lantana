module

public import NoStepIndex.HeapLang.Sig.Invariants

/-! # The standard signatures

`heapSig` is the signature of a user who adds nothing: the heap, the standard ghost constructor,
the standard nodes and asks, the rank `ω`. A user who adds something names it, and only it, by the
field's name:
- first-order resources, `heapSig (ExtRes := M)`: a library asks `[Component A S.Base]`, found
  from `Component A M` (`Sig.BaseOf.component`);
- a ghost constructor, `heapSig (ExtGF := F)`: a library asks `[GhostIn F' S.GF]`, found from
  `GhostIn F' F` (`Sig.GFOf.ghostIn`);
- nodes, `heapSig (extNodes := .single F)`, and asks, `heapSig (extAsks := .single F)`: a library
  asks their membership, `[FragmentIn F S.nodes]` or `[FragmentIn F S.asks]`, found from the
  membership in the user's part (`Sig.nodesOf_fragmentIn`, `Sig.asksOf_fragmentIn`), and the
  installation of its algebra or validity, `[AlgebraIn S.level alg]` or
  `[ValidityIn S.theory V]`, found from the algebras and validities, which `heapSig` finds from
  the declarations of the libraries (`AlgebrasFor`, `ValiditiesFor`, `Model/Formula/Sum.lean`);
- a rank above `ω`, `heapSig (rank := r)`, with `RankLe ω r`.
A user whose algebras or validities no library declares builds the structure itself:
`{ ExtRes := …, ExtGF := …, extNodes := …, extAsks := …, rank := ω, extAlgebras := …,
extValidities := … }`.

## Main statements
`heapSig` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris ORA
open Iris.HeapLang (Exp Val)
open Ordinals Ordinals.Ordinal
open Formula

/-- The standard signature with the user's first-order resources `ExtRes`, ghost constructor
`ExtGF`, nodes `extNodes`, asks `extAsks` and rank `rank`, each by default nothing (`Unit`, the
constant unit constructor, no slot) and `ω`: the algebras of the nodes and the validities of the
asks are those that their libraries declare, found by instance search. -/
abbrev heapSig (ExtRes : Type := Unit) [UCMRA ExtRes]
    (ExtGF : Type 1 → Type 1 := fun _ => ULift Unit) [∀ X, UCMRA (ExtGF X)]
    (extNodes : Signature.{1} := Signature.none) (extAsks : Signature.{1} := Signature.none)
    (rank : Ordinal.{0} := ω) [RankLe ω rank]
    {extAlgebras : Algebras (Sig.nodesOf extNodes) (Sig.asksOf extAsks) (Sig.BaseOf ExtRes)
      (Sig.GFOf extNodes extAsks ExtGF) rank extNodes}
    [AlgebrasFor extNodes (Sig.nodesOf extNodes) (Sig.asksOf extAsks) (Sig.BaseOf ExtRes)
      (Sig.GFOf extNodes extAsks ExtGF) rank extAlgebras]
    {extValidities :
      Validities (Sig.levelOf ExtRes ExtGF extNodes extAsks rank extAlgebras) extAsks}
    [ValiditiesFor extAsks (Sig.levelOf ExtRes ExtGF extNodes extAsks rank extAlgebras)
      extValidities] [extValidities.PreservesFitsAll] :
    Sig :=
  ⟨ExtRes, ExtGF, extNodes, extAsks, rank, extAlgebras, extValidities⟩

end NoStepIndex

end
