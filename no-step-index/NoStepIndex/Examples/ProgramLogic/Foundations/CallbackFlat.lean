module

public import NoStepIndex.Examples.Model.Inv.Flat
public import NoStepIndex.Lib.Heap.HeapPred
public import NoStepIndex.ProgramLogic.WeakestPre.Adequacy
public import NoStepIndex.Examples.ProgramLogic.Foundations.Callback

/-! # The callback on a flat world

The callback of `Examples/ProgramLogic/Foundations/Callback.lean` on the flat world of
`Examples/Model/Inv/Flat.lean` over the heap, with no ranks at all (`docs/two-foundations.md` §3).
Its cells are its names, and the domain is every cell. The label of the invariant of the heap cell
`l` is `l`, and the decoder at a knowledge is the body of the heap cell, so the equation that the
interface asks holds by definition (`realizes`). The decoder at
what is known mentions the tasks, which are what is known of the validity: no equation between
propositions is solved. The program is safe from the empty heap (`demo_safe`).

Main statements: `flat_adequacy`, `realizes`, `demo_safe`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Foundations.CallbackFlat
open Inv.Flat Foundations.Callback Iris.Std.LawfulSet
open Iris Iris.BI
open Iris.ProgramLogic Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)

/-- The propositions: the flat world over the heap, whose labels are the locations. -/
abbrev WProp : Type := FlatProp (HeapCam Loc (Option Val)) Loc

/-- The heap of the flat world: the heap algebra, the left factor of the world. -/
instance flatHeap : HeapG WProp Loc (Option Val) := HeapG.ofComponent Component.left

/-- Safety at any decoder: a program with a closed weakest precondition over every cell, at the
full mask, never gets stuck from the empty heap, in any thread (`pwp_progress`,
`Inv.Flat.initial_ownBase`). -/
theorem flat_adequacy {e : Exp} {d : Loc → WProp}
    (h : ⊢ pwp NSet.univ d ∅ ⊥ NSet.univ e (fun _ => iprop(True)))
    (es' : List Exp) (σ' : State) (hsteps : ([e], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  pwp_progress (Inv.Flat.initial_ownBase (HeapCam.auth_valid (heapOf default)))
    (bupd_exists_intro_trans d (sep_emp.2.trans ((sep_mono_right h).trans fupd_intro))) hsteps

/-- The layout of the flat world: every cell and every name, the label of the heap cell `l` is
`l`, and the decoder at a knowledge `G` is the body of the heap cell at `G`. -/
abbrev cells : Layout WProp Nat Nat Loc where
  domain := NSet.univ
  nspace := NSet.univ
  label := id
  dec G := Layout.body G

/-- The layout realizes the interface: the domain is every cell, and the equation of the decoder
is its definition. -/
theorem realizes : cells.Realizes where
  mem_domain _ k _ := NSet.mem_univ k
  fresh _ xs :=
    let ⟨k, _, hk⟩ := PredInfinite.true xs
    ⟨k, ⟨NSet.mem_univ k, NSet.mem_univ k, trivial⟩, hk⟩
  read _ _ _ := rfl

/-- From the empty heap no thread of `demo` gets stuck. The second call of the callback loops. -/
theorem demo_safe (es' : List Exp) (σ' : State)
    (hsteps : ([demo], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  flat_adequacy realizes.demo_closed es' σ' hsteps

end Foundations.CallbackFlat
end NoStepIndex

end
