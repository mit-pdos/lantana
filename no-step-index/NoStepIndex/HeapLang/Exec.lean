module

public import NoStepIndex.HeapLang.Reshape

/-! # HeapLang: concrete executions

Helpers about concrete executions of HeapLang programs, for the examples that feed one to
adequacy (`Examples/ProgramLogic/Contracts/SlotContract.lean`, `Examples/ProgramLogic/Labels/SameInvariantWP.lean`,
`Examples/ProgramLogic/Basics/InvNotCovariant.lean`, `Examples/ProgramLogic/Contracts/ContinuationInvariant.lean`); they are
not program logic. `cellState l v` is the state whose heap has the one cell `l`, holding `v`
(`heapOf_cellState_self`, from `heapOf_initHeap_one_self`); `erasedSteps_of_baseStep` turns a
base step of a thread alone into an execution of its thread pool, and
`erasedStep_of_baseStep_reshape` a base step of the first redex, in its evaluation context
(`Reshape`), into one step of the thread pool (`erasedSteps_tail_baseStep_reshape` extends an
execution by it); an application of a literal to a value is stuck (`not_notStuck_app_lit`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

/-- After writing one cell, the cell holds what was written. -/
theorem heapOf_initHeap_one_self (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) l = some o := by
  rw [heapOf_initHeap_one, Heap.set_self]

/-- The state whose heap has the one cell `l`, holding `v` (the initial state of a run). -/
def cellState (l : Loc) (v : Val) : State := (default : State).initHeap l 1 (some v)

/-- The cell of `cellState l v` holds `v`. -/
theorem heapOf_cellState_self (l : Loc) (v : Val) : heapOf (cellState l v) l = some (some v) :=
  heapOf_initHeap_one_self _ _ _

/-- A base step of a thread alone is an execution of its thread pool: the thread takes the step
and the forked threads join the pool. (For a concrete execution to feed to adequacy.) -/
theorem erasedSteps_of_baseStep {e e' : Exp} {σ σ' : State} {obs : List HeapLang.Observation}
    {efs : List Exp} (h : HeapLang.BaseStep e σ obs e' σ' efs) :
    ([e], σ) -·->ₜₚ* (e' :: efs, σ') :=
  .tail .refl ⟨obs, Step.atomic (t₁ := []) (t₂ := []) (EctxLanguage.primStep_of_baseStep h)⟩

/-- An application of a literal to a value is stuck: it is not a value, and it takes no step (its
subexpressions are values, and the only base step of an application of values is the β-step of
a function). (For the end of a concrete execution fed to adequacy.) -/
theorem not_notStuck_app_lit {l : BaseLit} {v : Val} {σ : State} :
    ¬NotStuck (hl(v(#l) v(&v)), σ) := by
  rintro (h | ⟨obs, e', σ', efs, hstep⟩)
  · exact absurd h (by simp [ToVal.toVal])
  · have hsub : EctxLanguage.SubredexesAreValues hl(v(#l) v(&v)) :=
      EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
        cases Ki <;> cases heq <;> rfl
    cases EctxLanguage.baseStep_of_primStep hstep hsub

/-- A base step of the first redex `r` of `e` (found by `Reshape`, as for `hl_bind`), inside its
evaluation context, is a step of the thread pool `[e]`, which the forked threads join. (For a
concrete execution to feed to adequacy, one step at a time.) -/
theorem erasedStep_of_baseStep_reshape {e r r' : Exp} {ctx : Exp → Exp} [h : Reshape e ctx r]
    {σ σ' : State} {obs : List HeapLang.Observation} {efs : List Exp}
    (hs : HeapLang.BaseStep r σ obs r' σ' efs) : ([e], σ) -·->ₜₚ (ctx r' :: efs, σ') := by
  have := h.context
  rw [← h.fill_eq]
  exact ⟨obs, Step.atomic (t₁ := []) (t₂ := [])
    (Context.primStep_fill (EctxLanguage.primStep_of_baseStep hs))⟩

/-- An execution of one thread extended by a base step of the first redex of its last
expression, in its evaluation context, that forks no thread. (For a concrete execution of several
steps: start from `.refl` and add one step at a time.) -/
theorem erasedSteps_tail_baseStep_reshape {e₀ e r r' : Exp} {ctx : Exp → Exp} [Reshape e ctx r]
    {σ₀ σ σ' : State} {obs : List HeapLang.Observation} (h : ([e₀], σ₀) -·->ₜₚ* ([e], σ))
    (hs : HeapLang.BaseStep r σ obs r' σ' []) : ([e₀], σ₀) -·->ₜₚ* ([ctx r'], σ') :=
  .tail h (erasedStep_of_baseStep_reshape hs)

end NoStepIndex

end
