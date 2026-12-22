/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Printing
public import NoStepIndex.ProofMode.Codes

/-! # Stored tasks

A task `f a` that discharges the obligations `K` is a stored program: a thread with the children
and the bill `D`, and `μ` units of fuel at the layer `ℓt` for each obligation of `D`, runs `f a`
from a parent `p` of `K` and gets its children and its bill back, with `K` gone from the children
of `p`. What a knowledge `G` holds of the task is the triple claims of these runs at every bill,
parent and context, `knownRuns G ℓt μ f a K`, and `isTask G ℓ f a K` hides the measure and a
layer `ℓt < ℓ`. Both depend on the knowledge, so neither has a code of its own (`HasCode`): an
invariant stores them as the codes `knownRunsCode` and `taskCode`, which mean them.

The runs are known from the first step of `f a` and a specification of the reduct at every
generated knowledge (`knownRuns_intro`), hold at every generated knowledge (`knownRuns_le`,
`isTask_le`), and run at `G` as a specification of `f a` (`knownRuns_run`).

## Main statements
`knownRuns`, `knownRunsCode`, `isTask`, `taskCode`, `knownRuns_intro`, `knownRuns_run`,
`isTask_intro`, `isTask_le`, `isTask_mono` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Task
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Iris.ProgramLogic.Language.Notation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.Measure

variable {S : Sig}

/-! ## The task -/

/-- The runs of the task `f a` that discharges `K`, as `G` holds them: at every bill `D`, parent
`p` of `K` with the children `K'` and context, the thread `j` with the children and the bill `D`
and `μ` units of fuel at the layer `ℓt` for each obligation of `D` runs `f a` and gets its
children and its bill back, with `K` gone from the children of `p`. -/
def knownRuns (G : S.Know) (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) : S.iProp :=
  iprop(∀ (D : OblIds) (p : Parent) (K' : OblIds),
    known[G](l{{ thKids j D ∗ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g ℓt μ) ∗
        Par.kids p K' ∗ ⌜K ⊆ K'⌝ }}
      hl(v(&f) v(&a)) @ j ; ⊤
    l{{ _v, thKids j D ∗ thCarriers j D ∗ Par.kids p (K' \ K) }}))

/-- The code of the runs of a task, which an invariant stores. -/
abbrev knownRunsCode (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) : S.Code :=
  code(∀ D : OblIds, ∀ p : Parent, ∀ K' : OblIds,
    known(l{{ thKids j D ∗ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g ℓt μ) ∗
        Par.kids p K' ∗ ⌜K ⊆ K'⌝ }}
      hl(v(&f) v(&a)) @ j ; ⊤
    l{{ _v, thKids j D ∗ thCarriers j D ∗ Par.kids p (K' \ K) }}))

instance Means.knownRunsCode (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) :
    (knownRunsCode ℓt μ f a K : S.Code).Means (knownRuns · ℓt μ f a K) :=
  ⟨rfl⟩

/-- A task `f a` below the layer `ℓ` that discharges `K`, as `G` holds it: its runs, with the fuel
at a layer `ℓt < ℓ`. -/
def isTask (G : S.Know) (ℓ : Layer) (f a : Val) (K : OblIds) : S.iProp :=
  iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure, knownRuns G ℓt μ f a K)

/-- The code of a task, which an invariant stores. -/
abbrev taskCode (ℓ : Layer) (f a : Val) (K : OblIds) : S.Code :=
  code(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure, knownRunsCode ℓt μ f a K)

instance Means.taskCode (ℓ : Layer) (f a : Val) (K : OblIds) :
    (taskCode ℓ f a K : S.Code).Means (isTask · ℓ f a K) :=
  ⟨rfl⟩

/-! ## The laws -/

variable {G : S.Know} {ℓt ℓ : Layer} {μ : Measure} {f a : Val} {K : OblIds}

/-- The runs of a task are known from the first step of `f a`, a pure step to `e'`, and the
specification of `e'` from the frame `R` at every generated knowledge; the step costs one unit of
the fuel of each obligation of the bill. -/
theorem knownRuns_intro {R : S.iProp} {e' : Exp}
    (h : ∀ (G : S.Know) [S.Generated G] (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds),
      l{{ R ∗ thKids i D ∗ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗
          ⌜K ⊆ K'⌝ }}
        e' @ G ; i ; ⊤
      l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ K) }})
    (hstep : hl(v(&f) v(&a)) -ᵖ-> e' :=
      by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ knownRuns S.known ℓt (1 + μ) f a K := by
  unfold knownRuns
  refine forall_intro fun D => forall_intro fun p => forall_intro fun K' => ?_
  refine Sig.known_intro_pure_step_triple (fun G _ C i {r g} => ?_) hstep
  iintro %Φ ⟨HR, HK, HD, HF, HP, %hK⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF1, HF⟩
  ihave HF1 := Obl.fuels_init D 1 ℓt $$ HF1
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  iapply h G i D p K' C $$ %Φ [HT HR HK HD HF HP] HΦ
  iframe HT HR HK HD HF HP
  ipureintro
  exact hK

/-- A task runs at `G` from its runs that `G` holds: the specification of `f a` at every bill,
parent and context. -/
theorem knownRuns_run (G : S.Know) (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds)
    (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds) :
    l{{ knownRuns G ℓt μ f a K ∗ thKids i D ∗ thCarriers i D ∗
        ([∗set] g ∈ D, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ }}
      hl(v(&f) v(&a)) @ G ; i ; ⊤
    l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ K) }} := by
  lwp_start
  iintro ⟨Hrun, HK, HD, HF, HP, %hK⟩ HΦ
  unfold knownRuns
  lwp_apply Hrun $$ %D %p %K' [$HK $HD $HF $HP] with %v ⟨HT, HK, HD, HP⟩
  · ipureintro
    exact hK
  iapply HΦ
  iframe HT HK HD HP

/-- What is known of a task holds at every generated knowledge. -/
theorem knownRuns_le [S.Generated G] :
    knownRuns S.known ℓt μ f a K ⊢ knownRuns G ℓt μ f a K := by
  unfold knownRuns
  iintro H %D %p %K'
  iexact H

/-- A task from its runs, with the fuel at a layer `ℓt < ℓ`. -/
theorem isTask_intro (h : ℓt < ℓ) : knownRuns G ℓt μ f a K ⊢ isTask G ℓ f a K := by
  unfold isTask
  iintro H
  iexists ℓt
  isplitr
  · ipureintro
    exact h
  iexists μ
  iexact H

/-- A task below `ℓ` is below every layer above `ℓ`. -/
theorem isTask_mono {ℓ' : Layer} (h : ℓ ≤ ℓ') : isTask G ℓ f a K ⊢ isTask G ℓ' f a K := by
  unfold isTask
  iintro ⟨%ℓt, %hlt, %μ, H⟩
  iexists ℓt
  isplitr
  · ipureintro
    exact Ordinal.lt_of_lt_of_le hlt h
  iexists μ
  iexact H

/-- A task that is known holds at every generated knowledge. -/
theorem isTask_le [S.Generated G] : isTask S.known ℓ f a K ⊢ isTask G ℓ f a K := by
  unfold isTask
  iintro ⟨%ℓt, %hlt, %μ, H⟩
  iexists ℓt
  isplitr
  · ipureintro
    exact hlt
  iexists μ
  iapply knownRuns_le $$ H

end Lantana.HeapLang.Task

end
