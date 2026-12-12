module

public import NoStepIndex.Model.Inv.Flat
public import NoStepIndex.Model.Heap.HeapCam
public import NoStepIndex.ProgramLogic.Judgment.Adequacy
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback

/-! # The callback on a flat world

The callback of `NoStepIndex/Examples/ProgramLogic/Foundations/Callback.lean` on a world with no
ranks at all: the flat world of `NoStepIndex/Model/Inv/Flat.lean` over the heap, whose labels are
the locations. Nothing here mentions a rank, a fitting or a floor.

The label of the invariant of the cell `l` is `l` itself, and the decoder at a knowledge `G` is
the body of the cell, `body G` (`cells`). So the equation that the interface asks of the decoder
holds by definition, at every knowledge (`realizes`). The decoder at what is known,
`body cells.task`, mentions the tasks, and the tasks are what is known of the validity of the
claims (`Claims.known`), which takes the decoder as a function of the knowledge: no equation
between propositions is solved. The closed judgment that the interface proves is safety from the
empty heap (`flat_safety`), at any decoder.

| Statement | Here |
|---|---|
| the heap on the flat world | `flatHeap` |
| safety from a closed judgment over all names, at any decoder | `flat_safety` |
| the layout: the label is the location, the decoder is the body | `cells` |
| the layout realizes the interface, by `rfl` | `realizes` |
| `demo` is safe from the empty heap | `demo_safe` | -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackFlat
open Flat Callback
open Iris Iris.BI Iris.ProofMode ORA Pred BigSepL2
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- The propositions: the flat world over the heap, whose labels are the locations. -/
abbrev Logic : Type := FlatProp (HeapCam Loc (Option Val)) Loc

/-- The heap of the flat world: ownership of the authoritative heap and of its fragments in the
base. -/
instance flatHeap : HeapG Logic Loc (Option Val) where
  heapInterp σ := ownB (HeapCam.auth σ)
  pointsToFrac l q v := ownB (HeapCam.fragFrac l q v)
  pointsToFrac_lookup :=
    ownB_op.2.trans <| ownB_valid.trans <| pure_mono HeapCam.lookup_of_valid_auth_op_fragFrac
  pointsToFrac_valid := ownB_valid.trans <| pure_mono HeapCam.fragFrac_valid_iff.mp
  pointsToFrac_agree :=
    ownB_op.2.trans <| ownB_valid.trans <| pure_mono HeapCam.eq_of_valid_fragFrac_op_fragFrac
  pointsToFrac_add {l q₁ q₂ v} := HeapCam.fragFrac_op_fragFrac l q₁ q₂ v ▸ ownB_op
  heap_update {σ l _} _ :=
    ownB_op.2.trans <| (ownB_update (HeapCam.auth_op_frag_update (Heap.set_self σ l _)
      fun _ h => Heap.set_of_ne σ _ h)).trans <| bupd_mono ownB_op.1
  heap_alloc {σ l} _ hσ :=
    (ownB_update (HeapCam.auth_alloc_update hσ (Heap.set_self σ l _)
      fun _ h => Heap.set_of_ne σ _ h)).trans <| bupd_mono ownB_op.1

/-- **Safety**, at any decoder: a program with a closed judgment over all names never gets stuck
from the empty heap, in any thread. -/
theorem flat_safety {e : Exp} {d : Loc → Logic}
    (h : ⊢ pwp NSet.univ d ∅ ⊥ NSet.univ e (fun _ => iprop(True)))
    (es : List Exp) (σ : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ t ∈ es, NotStuck (t, σ) := by
  intro t ht
  obtain ⟨_, _, hn⟩ := (erasedStep_nSteps _ _).1 hsteps
  have start : ownB (HeapCam.auth (heapOf default)) ⊢
      iprop(stateInterp (default : State) ∗ wptp NSet.univ d [e] [fun _ => iprop(True)]) :=
    sep_emp.2.trans (sep_mono_right (h.trans
      (bigSepL2_singleton (Φ := fun _ e Φ => pwp NSet.univ d ∅ ⊥ NSet.univ e Φ)).symm.1))
  exact fupd_soundness_mask (HeapCam.auth_valid _) (start.trans (wptp_progress_steps hn ht))

/-- The layout of the flat world: every name, the label of the cell `l` is `l`, and the decoder
at a knowledge `G` is the body of the cell at `G`. -/
abbrev cells : Layout Logic Nat Loc where
  domain := NSet.univ
  ns := NSet.univ
  code := id
  decode G := Layout.body G

/-- **The layout realizes the interface**: the equation of the decoder is its definition. -/
theorem realizes : cells.Realizes where
  subset := NSet.Subset.refl _
  fresh _ xs :=
    let ⟨k, hk, _⟩ := NSet.infinite_univ xs
    ⟨k, hk, trivial, trivial, trivial⟩
  read _ _ _ := rfl

/-- **The program is safe** from the empty heap: no thread ever gets stuck. The second call of
the callback loops. -/
theorem demo_safe (es : List Exp) (σ : State)
    (hsteps : ([demo], (default : State)) -·->ₜₚ* (es, σ)) :
    ∀ t ∈ es, NotStuck (t, σ) :=
  flat_safety (d := cells.decode cells.task) realizes.demo_closed es σ hsteps

end Foundations.CallbackFlat
end NoStepIndex

end

end
