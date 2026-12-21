/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Program
public import Lantana.ProgramLogic.Fairness
public import Lantana.ProgramLogic.GuaranteeRules
public import Lantana.Lib.GhostVarAt

/-! # A language whose threads crash: the language, its ghost state, its state interpretation

A worker `work n` with `n` steps of work left, a killer and a reviver, over a boolean state "the
worker is alive"; the worker is crashed while the state is `false` (`instCrash`). The ghost state
of the language is one ghost variable that holds the state and whether the worker has finished
(`StVarR`), in any base that holds it (`StVarIn`); the state interpretation `crashInterp`, at the
rank zero, and the state fact `doneOrCrashed`.
See `docs/adequacy.md`, §6.

## Main statements
`Exp`, `Step`, `instCrash`, `fin`, `Shape`, `StVarR`, `StVarIn`, `stVar`, `crashInterp`,
`instLProgramG`, `instLProgramRank`, `doneOrCrashed`, `stateFact_doneOrCrashed` -/

@[expose] public noncomputable section

namespace Lantana.CrashWorker

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext)

/-! ## The language -/

/-- The expressions: a worker with `n` steps of work left, the killer, the reviver, the value. -/
inductive Exp where
  | work (n : Nat)
  | kill
  | revive
  | ret
  deriving DecidableEq

/-- The state: the worker is alive. -/
abbrev St := Bool

/-- The steps of a thread. -/
inductive Step : Exp → St → Exp → St → Prop where
  /-- The worker works. -/
  | work (n : Nat) : Step (.work (n + 1)) true (.work n) true
  /-- The worker finishes. -/
  | finish : Step (.work 0) true .ret true
  /-- A crashed worker loops. -/
  | idle (n : Nat) : Step (.work n) false (.work n) false
  /-- The killer kills. -/
  | kill (b : St) : Step .kill b .ret false
  /-- The killer gives up. -/
  | giveUp (b : St) : Step .kill b .ret b
  /-- The reviver revives. -/
  | revive (b : St) : Step .revive b .ret true

/-- The value of an expression: `ret` is the only one. -/
def Exp.toVal : Exp → Option Unit
  | .ret => some ()
  | _ => none

/-- The language of the worker, the killer and the reviver: no event, no fork. -/
instance instLanguage : Language Exp St Empty Unit where
  primStep | (e, σ), _, (e', σ', efs) => Step e σ e' σ' ∧ efs = []
  toVal := Exp.toVal
  ofVal _ := .ret
  coe_of_toVal_eq_some {e _} h := by cases e <;> first | rfl | cases h
  toVal_coe _ := rfl
  val_stuck h := by
    obtain ⟨h, -⟩ := h
    cases h <;> rfl

/-- The trivial evaluation contexts. -/
instance instEvContext : EvContext Exp Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- The worker is crashed while the state is `false`. -/
instance instCrash : Crash Exp St Empty Unit where
  crashed e σ := (∃ n, e = .work n) ∧ σ = false
  crashed_not_val := by
    rintro _ _ ⟨⟨n, rfl⟩, -⟩
    rfl

/-- The language declares no fairness assumption. -/
instance instAssumptions : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

theorem primStep_iff {e e' : Exp} {σ σ' : St} {es : List Empty} {efs : List Exp} :
    PrimStep.primStep (e, σ) es (e', σ', efs) ↔ Step e σ e' σ' ∧ efs = [] :=
  .rfl

/-! ## The pool -/

/-- The worker (thread `0`) has finished. -/
def fin (tp : ThreadPool Exp) : Bool := decide (tp[0]? = some .ret)

/-- Only thread `0` may be a worker, and it is a worker or has finished. -/
def Shape (tp : ThreadPool Exp) : Prop :=
  (∀ j n, tp[j]? = some (.work n) → j = 0) ∧
    ((∃ n, tp[0]? = some (.work n)) ∨ tp[0]? = some .ret)

/-! ## The ghost state -/

/-- The ghost state of the language: the ghost variable of the state and of "the worker has
finished". -/
def StVarR : Type := Option (GhostVarR (Bool × Bool))

/-- Found in one step. -/
instance StVarR.instUCMRA : UCMRA StVarR := by unfold StVarR; infer_instance

universe v v₁ v₂

/-- The base `B` holds the ghost state of the language. -/
class StVarIn (B : Type v) [UCMRA B] extends Component StVarR B

namespace StVarIn

/-- The ghost state of the language is a base. -/
instance refl : StVarIn StVarR where
  toComponent := Component.refl

/-- The ghost state of the language in the first factor of a product of bases. -/
instance left {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [StVarIn B₁] :
    StVarIn (B₁ × B₂) where
  toComponent := Component.left

/-- The ghost state of the language in the second factor of a product of bases. -/
instance right {B₁ : Type v₁} {B₂ : Type v₂} [UCMRA B₁] [UCMRA B₂] [StVarIn B₂] :
    StVarIn (B₁ × B₂) where
  toComponent := Component.right

/-- The ghost variable in the base. -/
@[instance_reducible] def var {B : Type v} [UCMRA B] [StVarIn B] :
    Component (Option (GhostVarR (Bool × Bool))) B :=
  toComponent

end StVarIn

/-! ## The state interpretation -/

section StateInterp
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [StVarIn B]

/-- A fraction `q` of the ghost variable of the state and of "the worker has finished". -/
abbrev stVar (q : Qp) (b f : Bool) : iProp B GF := ghostVarAt StVarIn.var (.own q) (b, f)

/-- The state interpretation: the shape of the pool and half of the ghost variable. -/
def crashInterp (σ : St) (tp : ThreadPool Exp) : iProp B GF :=
  iprop(⌜Shape tp⌝ ∗ stVar (Qp.half 1) σ (fin tp))

/-- The state interpretation lives in the base. -/
instance crashInterp_hasRank (σ : St) (tp : ThreadPool Exp) :
    HasRank (crashInterp (B := B) (GF := GF) σ tp) Rank.zero := by
  unfold crashInterp; infer_instance

/-- The parameters of a program of the language: it emits no event, so the state interpretation
ignores the events so far; forked threads have the postcondition `True`. -/
instance instLProgramG : LProgramG B GF Exp St Empty Unit where
  stateInterp σ _ tp := crashInterp σ tp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : St) (es : List Empty) (tp : ThreadPool Exp) :
    (stateInterp σ es tp : iProp B GF) = iprop(⌜Shape tp⌝ ∗ stVar (Qp.half 1) σ (fin tp)) :=
  rfl

/-- The program parameters live in the base: they fit at the rank zero. -/
instance instLProgramRank : LProgramRank B GF Exp St Empty Unit Rank.zero where
  fits_stateInterp σ _ tp := HasRank.fits (P := crashInterp σ tp)
  fits_forkPost _ _ := fits_true _

/-- The worker has finished or is crashed: a fraction of the ghost variable that says so. -/
def doneOrCrashed : iProp B GF :=
  iprop(∃ (q : Qp) (b f : Bool), stVar q b f ∗ ⌜b = false ∨ f = true⌝)

/-- `doneOrCrashed` lives in the base. -/
instance doneOrCrashed_hasRank : HasRank (doneOrCrashed (B := B) (GF := GF)) Rank.zero := by
  unfold doneOrCrashed; infer_instance

/-- `doneOrCrashed` reads the state: it is `false`, or the worker has finished. -/
instance stateFact_doneOrCrashed :
    StateFact (doneOrCrashed (B := B) (GF := GF)) (fun σ tp => σ = false ∨ fin tp = true) where
  state_fact σ _ tp := by
    rw [stateInterp_eq]
    unfold doneOrCrashed
    iintro ⟨⟨-, H₁⟩, %q, %b, %f, H₂, %h⟩
    ihave %he := ghostVarAt_agree $$ [$H₁ $H₂]
    ipureintro
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h

end StateInterp

end Lantana.CrashWorker
