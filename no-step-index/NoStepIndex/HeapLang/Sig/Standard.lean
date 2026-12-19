module

public import NoStepIndex.HeapLang.Sig.Invariants

/-! # The standard signatures

`heapSig` is the signature of a user who adds nothing beside the core; a user who adds something
names only that, by the field: `heapSig (ExtRes := M)`, `heapSig (ExtGF := F)`,
`heapSig (extNodes := .single F)`, `heapSig (extAsks := .single F)`, `heapSig (rank := r)`. A user
whose algebras or validities no library declares writes the structure `Sig` itself.

## Main statements
`heapSig` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris ORA
open Iris.HeapLang (Exp Val)
open Ordinals Ordinals.Ordinal
open Formula

/-- The standard signature with the user's first-order resources, ghost constructor, nodes, asks and
rank, by default nothing and `ω`: the algebras of the nodes and the validities of the asks are those
their libraries declare (`AlgebrasFor`, `ValiditiesFor`), found by instance search. -/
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
