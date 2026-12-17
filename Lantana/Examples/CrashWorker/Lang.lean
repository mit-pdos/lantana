/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic
public import Lantana.ProgramLogic
public import Lantana.Trace
public import Lantana.Trace.Cameras

/-! # A language whose threads crash: the language, its world, its state interpretation

A worker `work n` with `n` steps of work left, a killer and a reviver, over a boolean state "the
worker is alive"; the worker is crashed while the state is `false` (`instCrash`). The closed
world `CrashGF`, the state interpretation `crashInterp` and the state fact `doneOrCrashed`.
See `docs/adequacy.md`, §6.
-/

@[expose] public noncomputable section

namespace Lantana.CrashWorker

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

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
instance : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

/-- A step of the language. -/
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

/-! ## The closed world -/

section World

/-- The cameras of the example after those of the temporal layer: the ghost variable of the state
(slot 14), lifted to `Type 2`, the universe of fuel. -/
def crashG : GSig.{2} := fun
  | 14 => ⟨ULift.{2} (GhostVarR (Bool × Bool))⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The world: the closed world of the cameras of the temporal layer (`temporalG`) and
`crashG`. -/
abbrev CrashGF : WorldSig.{1} := WorldSig.closed (temporalG Empty Exp St Empty crashG)

instance : GhostVarG CrashGF (Bool × Bool) where
  elemG := ElemG.ofEqLift 14 rfl

end World

/-! ## The ghost state and the state interpretation -/

/-- The ghost state of the language: the temporal layer and the name of the ghost variable that
holds the state and whether the worker has finished. -/
class CrashGS (GF : WorldSig) extends toTemporalGS : TemporalGS Exp St Empty GF where
  [varG : GhostVarG GF (Bool × Bool)]
  /-- The name of the ghost variable. -/
  varName : GName

attribute [reducible, instance] CrashGS.varG

section
variable {GF : WorldSig} [CrashGS GF]

/-- A fraction `q` of the ghost variable of the state and of "the worker has finished". -/
abbrev stVar (q : Qp) (b f : Bool) : IProp GF := CrashGS.varName GF ↪VAR{.own q} (b, f)

/-- The state interpretation: the shape of the pool and half of the ghost variable. -/
def crashInterp (σ : St) (tp : ThreadPool Exp) : IProp GF :=
  iprop(⌜Shape tp⌝ ∗ stVar (Qp.half 1) σ (fin tp))

instance crashInterp_hasRank (σ : St) (tp : ThreadPool Exp) :
    HasRank (crashInterp (GF := GF) σ tp) Rank.zero := by
  unfold crashInterp; infer_instance

/-- The language emits no event: the state interpretation ignores the events so far. -/
instance instStateInterp : StateInterp Exp St Empty GF := ⟨fun σ _ tp => crashInterp σ tp⟩

/-- The program logic of the language: forked threads have the postcondition `True`. -/
instance instLantanaGS : LantanaGS Exp St Empty Unit GF where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : St) (es : List Empty) (tp : ThreadPool Exp) :
    (stateInterp σ es tp : IProp GF) = iprop(⌜Shape tp⌝ ∗ stVar (Qp.half 1) σ (fin tp)) :=
  rfl

/-- The worker has finished or is crashed: a fraction of the ghost variable that says so. -/
def doneOrCrashed : IProp GF :=
  iprop(∃ (q : Qp) (b f : Bool), stVar q b f ∗ ⌜b = false ∨ f = true⌝)

instance doneOrCrashed_hasRank : HasRank (doneOrCrashed (GF := GF)) Rank.zero := by
  unfold doneOrCrashed; infer_instance

/-- `doneOrCrashed` reads the state: it is `false`, or the worker has finished. -/
instance stateFact_doneOrCrashed :
    StateFact (doneOrCrashed (GF := GF)) (fun σ tp => σ = false ∨ fin tp = true) where
  state_fact σ _ tp := by
    rw [stateInterp_eq]
    unfold doneOrCrashed
    iintro ⟨⟨-, H₁⟩, %q, %b, %f, H₂, %h⟩
    icombine H₁ H₂ gives %⟨-, he⟩
    ipureintro
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h

end

end Lantana.CrashWorker
