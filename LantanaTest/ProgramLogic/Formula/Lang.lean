/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Lifting
public import Lantana.ProgramLogic.WeakestPre.PureSteps
public import Lantana.ProgramLogic.WeakestPre.Fits
public import Lantana.Lib.Heap.Heap

/-! # The language and the base of the tests of the formula layer

A language of cells and calls, in the shape of the language of workers of
`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`: no step forks or emits an event, no thread is
ever crashed, the language declares no fairness assumption, its evaluation contexts are trivial
and its base is closed. A value is `unit` or the task of a cell `l`. The call of the task of `l`
at `0` returns `unit`, at `n + 1` it swaps: the cell `l` takes the task of `l`, and what it held
is called at `n`. A load calls what a cell holds. The calls of a task are pure steps; the swap
and the load are steps on the heap. The state is a heap of values, and the state interpretation
its authority (`Lantana/Lib/Heap/Heap.lean`), so that a thread holds its bill itself and pays
its steps from it; a pure step has the trivial token. The steps on the heap are lifted here
(`glwp_swap`, `glwp_load`), with the masks open around the step, so that the cell may be read
from an invariant. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Formula.Lang

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.Language (PurePrimStep)
open Ordinals (Ordinal)

/-! ## The language -/

/-- The values: `unit`, and the task of the cell `l`. -/
inductive Val where
  | unit
  | task (l : Nat)
  deriving DecidableEq

/-- The expressions: a value, the call of `f` at `n`, the swap of the cell `l` before the call of
what it held at `n`, and the call of what the cell `l` holds at `n`. -/
inductive Exp where
  | val (v : Val)
  | call (f : Val) (n : Nat)
  | swap (l n : Nat)
  | load (l n : Nat)

/-- The state: a heap of values. -/
abbrev St := NatMap Val

/-- The steps of a thread, with their events and forked threads. -/
inductive Step : Exp → St → List Unit → Exp → St → List Exp → Prop where
  /-- The task at `0` returns `unit`. -/
  | callZero (l : Nat) (σ : St) : Step (.call (.task l) 0) σ [] (.val .unit) σ []
  /-- The task of `l` at `n + 1` swaps the cell `l`. -/
  | callSucc (l n : Nat) (σ : St) : Step (.call (.task l) (n + 1)) σ [] (.swap l n) σ []
  /-- The cell `l` takes the task of `l`; what it held is called. -/
  | swap (l n : Nat) (σ : St) (t : Val) (h : get? σ l = some t) :
      Step (.swap l n) σ [] (.call t n) (Std.insert σ l (.task l)) []
  /-- What the cell `l` holds is called. -/
  | load (l n : Nat) (σ : St) (t : Val) (h : get? σ l = some t) :
      Step (.load l n) σ [] (.call t n) σ []

/-- The value of an expression. -/
def Exp.toVal : Exp → Option Val
  | .val v => some v
  | _ => none

/-- The language of cells and calls. -/
instance instLanguage : Language Exp St Unit Val where
  primStep | (e, σ), es, (e', σ', efs) => Step e σ es e' σ' efs
  toVal := Exp.toVal
  ofVal := .val
  coe_of_toVal_eq_some {e _} h := by cases e <;> first | cases h; rfl | cases h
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
instance instCrash : Crash Exp St Unit Val where
  crashed _ _ := False
  crashed_not_val h := h.elim

/-- The language declares no fairness assumption. -/
instance instAssumptions : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

theorem primStep_iff {e e' : Exp} {σ σ' : St} {es : List Unit} {efs : List Exp} :
    PrimStep.primStep (e, σ) es (e', σ', efs) ↔ Step e σ es e' σ' efs :=
  .rfl

/-- The call of a task at `0` is a pure step. -/
theorem purePrimStep_callZero (l : Nat) :
    PurePrimStep (State := St) (Exp.call (.task l) 0) (.val .unit) where
  safe σ := ⟨_, _, _, .callZero l σ⟩
  deterministic h := by cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The call of a task at `n + 1` is a pure step. -/
theorem purePrimStep_callSucc (l n : Nat) :
    PurePrimStep (State := St) (Exp.call (.task l) (n + 1)) (.swap l n) where
  safe σ := ⟨_, _, _, .callSucc l n σ⟩
  deterministic h := by cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- No step changes which threads are crashed. -/
theorem keepsCrashed (i : ThreadId) (e : Exp) : KeepsCrashed (Ectx := Unit) i e :=
  KeepsCrashed.of_never (fun _ _ h => h) i e

/-- No step grants an attempt: the language declares no fairness assumption. -/
theorem neverGranted (i : ThreadId) (e : Exp) : NeverGranted (Ectx := Unit) (Idx := Empty) i e :=
  NeverGranted.of_empty i e

/-- The fuel of the call of a task at `n`: two steps for each swap and one for the last call. -/
def cost (n : Nat) : Nat := 2 * n + 1

/-! ## The base -/

/-- The base of the tests: the cells of the model, with no fairness assumption, those of the
trace layer of the language, and the heap. -/
def Base : Type 2 := ModelR Empty × TraceR Exp St Unit × HeapR Nat Val NatMap

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Empty Base := by unfold Base; infer_instance

/-- The cells of the trace layer in the base. -/
instance Base.traceIn : TraceIn Exp St Unit Base := by unfold Base; infer_instance

/-- The heap in the base. -/
instance Base.heapIn : HeapIn Nat Val NatMap Base := by unfold Base; infer_instance

/-! ## The program parameters -/

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The parameters of a program of cells: the state interpretation is the authority of the heap,
the postcondition of forked threads is `True`. -/
instance instLProgramG : LProgramG Base GF Exp St Unit Val where
  stateInterp σ _ _ := heapInterp σ
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : St) (es : List Unit) (tp : ThreadPool Exp) :
    (stateInterp σ es tp : iProp Base GF) = heapInterp σ :=
  rfl

/-- The program parameters have the rank zero. -/
instance programRank : LProgramRank Base GF Exp St Unit Val Rank.zero where
  fits_stateInterp σ _ _ := fits_heapInterp _ σ
  fits_forkPost _ _ := fits_true _

/-- The token of a pure step: nothing. -/
abbrev token : ThreadId → Exp → iProp Base GF := fun _ _ => iprop(True)

/-- A pure step keeps the trivial token and the heap. -/
instance pureExecSI (i : ThreadId) : PureExecSI (Ectx := Unit) (token (GF := GF)) i where
  pureExecSI _ _ _ := BIUpdate.intro

/-! ## The steps on the heap -/

variable {U : Type 3 → Type 3} [InvIn GF U] {β : Bound Ordinal.{2}}
  {d : Label Ordinal.{2} Base GF U → iProp Base GF} {J : LCallSpec Base GF Exp Val}
  {r g : LConf Base GF Exp Val → iProp Base GF} {i : ThreadId} {E E' : NSet Name}
  {Φ : Val → iProp Base GF}

/-- The swap of the cell `l`, paid with one unit of fuel of the bill `D`, from a cell found
after a masked update to `E'`: the cell takes the task of `l`, and the call of what it held at
`n` continues after a masked update back to `E`. -/
theorem glwp_swap (l n : Nat) (D : OblIds) :
    thCarriers i D ∗ Obl.fuels D 1 ∗ fupd β d E E' iprop(∃ t, pointsTo l (.own 1) t ∗
      (pointsTo l (.own 1) (.task l) -∗ thCarriers i D -∗
        fupd β d E' E (glwp β d J g g i E (.call t n) Φ))) ⊢
      glwp β d J r g i E (.swap l n) Φ := by
  iintro ⟨HD, HF, H⟩
  iapply glwp_lift_step_si rfl (keepsCrashed i _)
  iintro %K %σ₁ %es %tp %hK %hi Hs
  rw [stateInterp_eq]
  imod H with ⟨%t, Hl, Hk⟩
  ihave %hl := pointsTo_lookup $$ [$Hs $Hl]
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[], _, _, [], .swap l n σ₁ t hl⟩
  iexists D
  iframe HD HF
  iexists ∅
  isplitr
  · iapply Wit.layers_empty
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hng := neverGranted i _ K tp σ₁ es' e₂ σ₂ efs hK hi hstep
  rcases primStep_iff.mp hstep with _ | _ | ⟨_, _, _, t', ht'⟩ | _
  obtain rfl : t = t' := Option.some.inj (hl.symm.trans ht')
  imodintro
  isplitr
  · ipureintro
    exact hng
  iintro HD - -
  imod heap_update (σ := σ₁) (l := l) (v := t) (.task l) $$ [$Hs $Hl] with ⟨Hs, Hl⟩
  imod Hclose
  imod Hk $$ Hl HD with Hk
  imodintro
  rw [stateInterp_eq]
  iframe Hs
  iapply mupd_intro
  iframe Hk
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

/-- The load of the cell `l`, paid as `glwp_swap`: the cell is unchanged, and the call of what it
holds at `n` continues after a masked update back to `E`. -/
theorem glwp_load (l n : Nat) (D : OblIds) :
    thCarriers i D ∗ Obl.fuels D 1 ∗ fupd β d E E' iprop(∃ t, pointsTo l (.own 1) t ∗
      (pointsTo l (.own 1) t -∗ thCarriers i D -∗
        fupd β d E' E (glwp β d J g g i E (.call t n) Φ))) ⊢
      glwp β d J r g i E (.load l n) Φ := by
  iintro ⟨HD, HF, H⟩
  iapply glwp_lift_step_si rfl (keepsCrashed i _)
  iintro %K %σ₁ %es %tp %hK %hi Hs
  rw [stateInterp_eq]
  imod H with ⟨%t, Hl, Hk⟩
  ihave %hl := pointsTo_lookup $$ [$Hs $Hl]
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[], _, _, [], .load l n σ₁ t hl⟩
  iexists D
  iframe HD HF
  iexists ∅
  isplitr
  · iapply Wit.layers_empty
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hng := neverGranted i _ K tp σ₁ es' e₂ σ₂ efs hK hi hstep
  rcases primStep_iff.mp hstep with _ | _ | _ | ⟨_, _, _, t', ht'⟩
  obtain rfl : t = t' := Option.some.inj (hl.symm.trans ht')
  imodintro
  isplitr
  · ipureintro
    exact hng
  iintro HD - -
  imod Hclose
  imod Hk $$ Hl HD with Hk
  imodintro
  rw [stateInterp_eq]
  iframe Hs
  iapply mupd_intro
  iframe Hk
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

end LantanaTest.ProgramLogic.Formula.Lang

end
