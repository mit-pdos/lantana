/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Basic

/-! # The standard signatures

`heapSig` is the signature of a user who adds nothing beside the core: no fair choice, no
resource, no ghost constructor, no node, no ask, the rank `ω`. A user who adds something names
only that, by the field: `heapSig (Idx := I)`, `heapSig (ExtRes := M)`, `heapSig (ExtGF := F)`,
`heapSig (extNodes := .single F)`, `heapSig (extAsks := .single F)`, `heapSig (rank := r)`.
Resources over layers or measures, in `Type 1`, go to `ExtRes₁`, and resources over fuel, in
`Type 2`, to `ExtRes₂`, with no lift: the signature's resources are the three together
(`Standard.ResOf`). A user whose algebras or validities no library declares writes the structure
`Sig` itself.

Instance search at a signature written out is as fast as at a variable one when the user's
resources and ghost constructor are definitions with one instance per algebra, as
`HeapLang.Core`; a product written out in place is found too, a few times slower.

## Main statements
`heapSig` -/

@[expose] public noncomputable section

namespace Lantana
open Iris ORA NoStepIndex NoStepIndex.Formula
open Lantana.HeapLang
open Ordinals Ordinals.Ordinal

/-- The standard signature with the user's fair choices, first-order resources (by universe),
ghost constructor, nodes, asks and rank, by default nothing and `ω`: the algebras of the nodes and
the validities of the asks are those their libraries declare (`AlgebrasFor`, `ValiditiesFor`),
found by instance search. -/
abbrev heapSig (Idx : Type := Empty) [FairChoices Idx] (ExtRes : Type := Unit) [UCMRA ExtRes]
    (ExtRes₁ : Type 1 := ULift Unit) [UCMRA ExtRes₁] (ExtRes₂ : Type 2 := ULift Unit)
    [UCMRA ExtRes₂] (ExtGF : Type 3 → Type 3 := fun _ => ULift Unit) [∀ X, UCMRA (ExtGF X)]
    (extNodes : Signature.{3} := Signature.none) (extAsks : Signature.{3} := Signature.none)
    (rank : Ordinal.{2} := ω) [RankLe ω rank]
    {extAlgebras : Algebras (Standard.nodesOf extNodes) (Standard.asksOf Exp Val extAsks)
      (Standard.BaseOf (HeapLang.Core Idx) (Standard.ResOf ExtRes ExtRes₁ ExtRes₂))
      (Standard.GFOf Exp Val extNodes extAsks ExtGF) rank extNodes}
    [AlgebrasFor extNodes (Standard.nodesOf extNodes) (Standard.asksOf Exp Val extAsks)
      (Standard.BaseOf (HeapLang.Core Idx) (Standard.ResOf ExtRes ExtRes₁ ExtRes₂))
      (Standard.GFOf Exp Val extNodes extAsks ExtGF) rank extAlgebras]
    {extValidities : Validities (Standard.levelOf Exp Val (HeapLang.Core Idx)
      (Standard.ResOf ExtRes ExtRes₁ ExtRes₂) ExtGF extNodes extAsks rank extAlgebras) extAsks}
    [ValiditiesFor extAsks (Standard.levelOf Exp Val (HeapLang.Core Idx)
      (Standard.ResOf ExtRes ExtRes₁ ExtRes₂) ExtGF extNodes extAsks rank extAlgebras)
      extValidities]
    [extValidities.PreservesFitsAll] :
    Sig :=
  ⟨Idx, Standard.ResOf ExtRes ExtRes₁ ExtRes₂, ExtGF, extNodes, extAsks, rank, extAlgebras,
    extValidities⟩

end Lantana

end
