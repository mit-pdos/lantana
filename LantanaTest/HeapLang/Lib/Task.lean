/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Task

/-! # Tests of stored tasks

At a variable signature, the task that stores `1` at a location and discharges an obligation `k`
with the resources it captures:
* its runs, known from its β-step and the store (`Task.knownRuns_intro`), and a task below every
  layer above its own (`Task.isTask_intro`, `Task.isTask_mono`);
* the run at a generated knowledge (`Task.knownRuns_le`, `Task.knownRuns_run`);
* the codes mean the task and its runs. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.Task
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Task (knownRuns isTask knownRunsCode taskCode)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.Measure

/-- `λ x, x ← 1`. -/
def setOne : Val := hl_val(λ x, x ← #1)

section Variable
variable {S : Sig}

/-- The runs of `setOne #l` that discharge `k`, from the location and the leaf `k` with its whole
assignment: one unit of fuel for the β-step, one for the store. -/
theorem setOne_known (l : Loc) (k : OblId) (ℓt : Layer) :
    l ↦ hl_val(#0) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ⊢@{S.iProp}
      knownRuns S.known ℓt (1 + 1) setOne hl_val(#l) {k} := by
  unfold setOne
  refine Task.knownRuns_intro fun G _ i D p K' => ?_
  lwp_start
  iintro ⟨⟨Hl, Hk, Ha⟩, HK, HD, HF, HP, %hK⟩ HΦ
  ihave HF := Obl.fuels_init D 1 ℓt $$ HF
  lwp_store
  lwp_value
  have hk : k ∈ K' := hK _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
  imod Obl.discharge_leaf ⊤ p K' k hk $$ HP Hk Ha with ⟨HP, -⟩
  imodintro
  iapply HΦ
  iframe HT HK HD
  iapply Par.kids_congr _ $$ HP
  intro z
  simp only [OblIds.mem_erase, Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_singleton]
  grind

/-- The task is below the layer `1`, at the layer `0` of its fuel, and below every layer above. -/
example (l : Loc) (k : OblId) (ℓ : Layer) (h : 1 ≤ ℓ) :
    l ↦ hl_val(#0) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ⊢@{S.iProp}
      isTask S.known ℓ setOne hl_val(#l) {k} :=
  ((setOne_known l k 0).trans (Task.isTask_intro Ordinal.zero_lt_one)).trans (Task.isTask_mono h)

/-- A thread runs the task at a generated knowledge, from the resources it captures. -/
example (G : S.Know) [S.Generated G] (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds)
    (l : Loc) (k : OblId) (ℓt : Layer) (hk : k ∈ K') :
    l{{ l ↦ hl_val(#0) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ thKids i D ∗ thCarriers i D ∗
        ([∗set] g ∈ D, Obl.fuel g ℓt (1 + 1)) ∗ Par.kids p K' }}
      hl(v(&setOne) #l) @ G ; i ; ⊤
    l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ {k}) }} := by
  lwp_start
  iintro ⟨Hl, Hk, Ha, HK, HD, HF, HP⟩ HΦ
  ihave Hrun := setOne_known l k ℓt $$ [$Hl $Hk $Ha]
  ihave Hrun := Task.knownRuns_le (G := G) $$ Hrun
  lwp_apply Task.knownRuns_run G ℓt (1 + 1) setOne hl_val(#l) {k} i D p K' $$
    [$Hrun $HK $HD $HF $HP] with %v ⟨HT, HK, HD, HP⟩
  · ipureintro
    intro z hz
    rw [Iris.Std.LawfulSet.mem_singleton.mp hz]
    exact hk
  iapply HΦ
  iframe HT HK HD HP

/-- The code of the runs means the runs. -/
example (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) :
    (knownRunsCode ℓt μ f a K : S.Code).Means (knownRuns · ℓt μ f a K) :=
  inferInstance

/-- The code of a task means the task. -/
example (ℓ : Layer) (f a : Val) (K : OblIds) :
    (taskCode ℓ f a K : S.Code).Means (isTask · ℓ f a K) :=
  inferInstance

/-- An invariant stores a task from its runs. -/
example (N : Namespace) (ℓt ℓ : Layer) (h : ℓt < ℓ) (μ : Measure) (f a : Val) (K : OblIds) :
    knownRuns S.known ℓt μ f a K ⊢ S.fupd ⊤ ⊤ (S.inv N (taskCode ℓ f a K)) := by
  iintro H
  iapply Sig.inv_alloc N (taskCode ℓ f a K)
  iapply Task.isTask_intro h $$ H

end Variable

end LantanaTest.HeapLang.Lib.Task

end
