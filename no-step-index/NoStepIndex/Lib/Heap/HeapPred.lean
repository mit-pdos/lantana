module

public import NoStepIndex.Lib.Heap.HeapCam
public import NoStepIndex.Lib.Heap.Heap
public import NoStepIndex.Model.Logic.Own

/-! # The heap by ownership of the heap algebra

The model of the heap interface `HeapG` in the predicates `Pred M` on any resource algebra `M`
that has the heap algebra `HeapCam Loc Val` as a component (`HeapG.ofComponent`): the heap
interpretation owns the authority and a points-to assertion owns a fragment, so every law of the
interface is a law of the algebra. The tower takes it at its base (`instHeapG`,
`Lib/Heap/HeapTower.lean`), and the flat world of the examples at the left factor of its world
(`Examples/ProgramLogic/Foundations/CallbackFlat.lean`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u v w

/-- The heap interface in the predicates on `M`, through the component `c` of the heap algebra:
the heap interpretation owns the authority, and a points-to assertion a fragment. -/
abbrev HeapG.ofComponent {M : Type w} [UCMRA M] {Loc : Type u} {Val : Type v}
    (c : Component (HeapCam Loc Val) M) : HeapG (Pred M) Loc Val where
  heapInterp σ := ownOf c (HeapCam.auth σ)
  pointsToFrac l q v := ownOf c (HeapCam.fragFrac l q v)
  pointsToFrac_lookup :=
    ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono HeapCam.lookup_of_valid_auth_op_fragFrac
  pointsToFrac_valid := ownOf_valid.trans <| pure_mono HeapCam.fragFrac_valid_iff.mp
  pointsToFrac_agree :=
    ownOf_op.2.trans <| ownOf_valid.trans <| pure_mono HeapCam.eq_of_valid_fragFrac_op_fragFrac
  pointsToFrac_add {l q₁ q₂ v} := HeapCam.fragFrac_op_fragFrac l q₁ q₂ v ▸ ownOf_op
  heap_update {σ l _} _ :=
    ownOf_op.2.trans <| (ownOf_update (HeapCam.auth_op_frag_update (Heap.set_self σ l _)
      fun _ h => Heap.set_of_ne σ _ h)).trans <| bupd_mono ownOf_op.1
  heap_alloc {σ l} _ hσ :=
    (ownOf_update (HeapCam.auth_alloc_update hσ (Heap.set_self σ l _)
      fun _ h => Heap.set_of_ne σ _ h)).trans <| bupd_mono ownOf_op.1

end NoStepIndex

end
