module

public import NoStepIndex.Model.Inv.Flat
public import NoStepIndex.Model.Heap.HeapCam
public import NoStepIndex.ProgramLogic.Judgment.Adequacy
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback

/-! # The callback on a flat world

The callback of `Examples/ProgramLogic/Foundations/Callback.lean` on the flat world of
`Model/Inv/Flat.lean` over the heap, with no ranks at all (`docs/two-foundations.md` §3). The
label of the invariant of the cell `l` is `l`, and the decoder at a knowledge is the body of the
cell, so the equation that the interface asks holds by definition (`realizes`). The decoder at
what is known mentions the tasks, which are what is known of the validity: no equation between
propositions is solved. The program is safe from the empty heap (`demo_safe`).

Main statements: `flat_safety`, `realizes`, `demo_safe`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackFlat
open Flat Foundations.Callback
open Iris Iris.BI
open Iris.ProgramLogic Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)

/-- The propositions: the flat world over the heap, whose labels are the locations. -/
abbrev Logic : Type := FlatProp (HeapCam Loc (Option Val)) Loc

/-- The heap of the flat world: ownership of the authoritative heap and of its fragments in the
base. -/
instance flatHeap : HeapG Logic Loc (Option Val) where
  heapInterp σ := ownB (HeapCam.auth σ)
  pointsToFrac l q v := ownB (HeapCam.fragFrac l q v)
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

/-- Safety at any decoder: a program with a closed judgment over all names never gets stuck from
the empty heap, in any thread (`pwp_progress`, `Flat.initial_ownB`). -/
theorem flat_safety {e : Exp} {d : Loc → Logic}
    (h : ⊢ pwp NSet.univ d ∅ ⊥ NSet.univ e (fun _ => iprop(True)))
    (es : List Exp) (σ : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ t ∈ es, NotStuck (t, σ) :=
  pwp_progress (Flat.initial_ownB (HeapCam.auth_valid (heapOf default)))
    (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro)) hsteps

/-- The layout of the flat world: every name, the label of the cell `l` is `l`, and the decoder
at a knowledge `G` is the body of the cell at `G`. -/
abbrev cells : Layout Logic Nat Loc where
  domain := NSet.univ
  ns := NSet.univ
  code := id
  decode G := Layout.body G

/-- The layout realizes the interface: the equation of the decoder is its definition. -/
theorem realizes : cells.Realizes where
  subset := NSet.Subset.refl _
  fresh _ xs :=
    let ⟨k, hk, _⟩ := NSet.infinite_univ xs
    ⟨k, hk, trivial, trivial, trivial⟩
  read _ _ _ := rfl

/-- From the empty heap no thread of `demo` gets stuck. The second call of the callback loops. -/
theorem demo_safe (es : List Exp) (σ : State)
    (hsteps : ([demo], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ t ∈ es, NotStuck (t, σ) :=
  flat_safety (d := cells.decode cells.task) realizes.demo_closed es σ hsteps

end Foundations.CallbackFlat
end NoStepIndex

end

end
