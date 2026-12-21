/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.WeakestPre

/-! # The language and the base of the tests of the weakest precondition

A language of workers: a worker with `n` steps of work left steps to one with `n - 1`, and the
last step returns the value; the state is trivial, no step forks or emits an event, no thread is
ever crashed, and the language declares no fairness assumption. Its evaluation contexts are
trivial. The base is closed, as a development states it: a definition with its own algebra and
its own memberships, holding the cells of the model and those of the trace layer of the language.
The state interpretation is a ledger of the threads' bills: each thread holds a bill with the
fuel of the steps its program has left; forked threads have the postcondition `True`. The tests
of the weakest precondition use `Exp`, `Base` and the ledger. See
`LantanaTest/ProgramLogic/TraceCells.lean` for the base of the trace layer of HeapLang. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.Lang

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)

/-! ## The language -/

/-- The expressions: a worker with `n` steps of work left before it finishes, the value. -/
inductive Exp where
  | work (n : Nat)
  | ret
  deriving DecidableEq

/-- The state: nothing. -/
abbrev St := Unit

/-- The steps of a thread, with their events and forked threads. -/
inductive Step : Exp → St → List Unit → Exp → St → List Exp → Prop where
  /-- The worker works. -/
  | work (n : Nat) : Step (.work (n + 1)) () [] (.work n) () []
  /-- The worker finishes. -/
  | finish : Step (.work 0) () [] .ret () []

/-- The value of an expression: `ret` is the only one. -/
def Exp.toVal : Exp → Option Unit
  | .ret => some ()
  | _ => none

/-- The language of workers. -/
instance instLanguage : Language Exp St Unit Unit where
  primStep | (e, σ), es, (e', σ', efs) => Step e σ es e' σ' efs
  toVal := Exp.toVal
  ofVal _ := .ret
  coe_of_toVal_eq_some {e _} h := by cases e <;> first | rfl | cases h
  toVal_coe _ := rfl
  val_stuck h := by cases h <;> rfl

/-- The trivial evaluation contexts. -/
instance instEvContext : EvContext Exp Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- No thread is ever crashed. -/
instance instCrash : Crash Exp St Unit Unit where
  crashed _ _ := False
  crashed_not_val h := h.elim

/-- The language declares no fairness assumption. -/
instance instAssumptions : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

theorem primStep_iff {e e' : Exp} {σ σ' : St} {es : List Unit} {efs : List Exp} :
    PrimStep.primStep (e, σ) es (e', σ', efs) ↔ Step e σ es e' σ' efs :=
  .rfl

theorem not_crashed (tp : ThreadPool Exp) (σ : St) (j : ThreadId) : ¬ Cfg.Crashed (tp, σ) j :=
  fun ⟨_, _, h⟩ => h

/-- The steps that a program has left: the fuel it needs. -/
def cost : Exp → Nat
  | .work n => n + 1
  | .ret => 0

/-! ## The base -/

/-- The base of the tests: the cells of the model, with no fairness assumption, and those of the
trace layer of the language. -/
def Base : Type 2 := ModelR Empty × TraceR Exp St Unit

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Empty Base := by unfold Base; infer_instance

/-- The cells of the trace layer in the base. -/
instance Base.traceIn : TraceIn Exp St Unit Base := by unfold Base; infer_instance

/-! ## The ledger -/

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The entry of thread `j` running `e`: its bill `D`, with the fuel of `D` that `e` needs. -/
abbrev entry (j : ThreadId) (e : Exp) : iProp Base GF :=
  iprop(∃ D, thCarriers j D ∗ Obl.fuels D (cost e : Measure))

/-- The ledger of a pool: the entry of every thread. -/
def ledger (tp : ThreadPool Exp) : iProp Base GF := iprop([∗list] j ↦ e ∈ tp, entry j e)

/-- The parameters of a program of workers: the ledger, and the postcondition `True` of forked
threads. -/
instance instLProgramG : LProgramG Base GF Exp St Unit Unit where
  stateInterp _ _ tp := ledger tp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : St) (es : List Unit) (tp : ThreadPool Exp) :
    (stateInterp σ es tp : iProp Base GF) = ledger tp :=
  rfl

/-- The entry of a thread of the pool comes out of the ledger, and goes back for any program. -/
theorem ledger_acc {tp : ThreadPool Exp} {i : ThreadId} {e : Exp} (hi : tp[i]? = some e) :
    ledger (GF := GF) tp ⊢ entry i e ∗ ∀ e', entry i e' -∗ ledger (tp.set i e') := by
  unfold ledger
  exact BigSepL.bigSepL_insert_acc hi

/-- The entry of a thread of the pool comes out of the ledger, and goes back for the same
program. -/
theorem ledger_acc_self {tp : ThreadPool Exp} {i : ThreadId} {e : Exp} (hi : tp[i]? = some e) :
    ledger (GF := GF) tp ⊢ entry i e ∗ (entry i e -∗ ledger tp) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
  have h := (ledger_acc (GF := GF) hi).trans (sep_mono_right (forall_elim e))
  have hset : tp.set i e = tp := by rw [← heq]; exact List.set_getElem_self hlt
  rwa [hset] at h

end LantanaTest.ProgramLogic.WeakestPre.Lang
