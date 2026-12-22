/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.Task

/-! # Tests of stored tasks paid by units

At a variable signature, the task that stores `1` at a location and discharges an obligation `k`
with the resources it captures, its runs paid by a unit of its depth:
* its runs, known from its β-step and the store (`Task.Budgeted.knownRuns_intro`), and a task
  below every layer above its own, by the original's laws (`Task.isTask_intro`,
  `Task.isTask_mono`);
* the run from a unit at a generated knowledge (`Task.knownRuns_le`,
  `Task.Budgeted.knownRuns_run`), and a client with a depth of its own above the task's, whose
  call of the task is paid by `gas_unit`;
* an invariant stores the task paid by units through the original's code. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.Task
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Task (isTask taskCode)
open Lantana.HeapLang.Task.Budgeted (knownRuns)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig

/-- `λ x, x ← 1`. -/
def setOne : Val := hl_val(λ x, x ← #1)

/-- The depth of `setOne`, which calls nothing. -/
abbrev setOneDepth : Depth := Depth.above []

/-- A client that runs `setOne` and returns its result. -/
def runSetOne : Val := hl_val(λ x, let v := v(&setOne) x; v)

/-- The depth of `runSetOne`, above that of `setOne`. -/
abbrev runSetOneDepth : Depth := Depth.above [setOneDepth]

section Variable
variable {S : Sig}

/-- The runs of `setOne #l` that discharge `k`, paid by a unit of `setOneDepth`, from the location
and the leaf `k` with its whole assignment: the unit pays the β-step and the store. -/
theorem setOne_known (l : Loc) (k : OblId) (ℓt : Layer) :
    l ↦ hl_val(#0) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ⊢@{S.iProp}
      knownRuns S.known ℓt setOneDepth setOne hl_val(#l) {k} := by
  unfold setOne
  refine Task.Budgeted.knownRuns_intro (.steps 1) trivial fun G _ i D p K' => ?_
  lwp_start
  iintro ⟨⟨Hl, Hk, Ha⟩, HK, HD, HF, HP, %hK⟩ HΦ
  ihave HF := Budget.paid_steps 1 $$ HF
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

/-- A task paid by units is a task: below the layer `1`, at the layer `0` of its units, and below
every layer above. -/
example (l : Loc) (k : OblId) (ℓ : Layer) (h : 1 ≤ ℓ) :
    l ↦ hl_val(#0) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ⊢@{S.iProp}
      isTask S.known ℓ setOne hl_val(#l) {k} :=
  ((setOne_known l k 0).trans (Task.isTask_intro Ordinal.zero_lt_one)).trans (Task.isTask_mono h)

/-- A thread runs the task at a generated knowledge from a unit of its depth, from the resources
it captures. -/
example (G : S.Know) [S.Generated G] (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds)
    (l : Loc) (k : OblId) (ℓt : Layer) (hk : k ∈ K') :
    l{{ l ↦ hl_val(#0) ∗ oblKids k ∅ ∗ Obl.assigned k 1 ∗ thKids i D ∗ thCarriers i D ∗
        Budget.unit D ℓt setOneDepth ∗ Par.kids p K' }}
      hl(v(&setOne) #l) @ G ; i ; ⊤
    l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ {k}) }} := by
  lwp_start
  iintro ⟨Hl, Hk, Ha, HK, HD, HB, HP⟩ HΦ
  ihave Hrun := setOne_known l k ℓt $$ [$Hl $Hk $Ha]
  ihave Hrun := Task.knownRuns_le (G := G) $$ Hrun
  lwp_apply Task.Budgeted.knownRuns_run G ℓt setOneDepth setOne hl_val(#l) {k} i D p K' $$
    [$Hrun $HK $HD $HB $HP] with %v ⟨HT, HK, HD, HP⟩
  · ipureintro
    intro z hz
    rw [Iris.Std.LawfulSet.mem_singleton.mp hz]
    exact hk
  iapply HΦ
  iframe HT HK HD HP

/-- A client that runs a task it holds the runs of, paid by a unit of its own depth: the call is
paid by a unit of the task's depth from the client's gas. -/
theorem runSetOne_spec (G : S.Know) (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds)
    (l : Loc) (k : OblId) (ℓt : Layer) (hk : k ∈ K') :
    l{{ knownRuns G ℓt setOneDepth setOne hl_val(#l) {k} ∗ thKids i D ∗ thCarriers i D ∗
        Budget.unit D ℓt runSetOneDepth ∗ Par.kids p K' }}
      hl(v(&runSetOne) #l) @ G ; i ; ⊤
    l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ {k}) }} := by
  lwp_start
  iintro ⟨Hrun, HK, HD, HB, HP⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold runSetOne
  gas_pures
  gas_unit HB : setOneDepth
  lwp_apply Task.Budgeted.knownRuns_run G ℓt setOneDepth setOne hl_val(#l) {k} i D p K' $$
    [$Hrun $HK $HD $HB $HP] with %v ⟨HT, HK, HD, HP⟩
  · ipureintro
    intro z hz
    rw [Iris.Std.LawfulSet.mem_singleton.mp hz]
    exact hk
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HK HD HP

/-- An invariant stores a task paid by units through the original's code of a task. -/
example (N : Namespace) (ℓt ℓ : Layer) (h : ℓt < ℓ) (d : Depth) (f a : Val) (K : OblIds) :
    knownRuns S.known ℓt d f a K ⊢ S.fupd ⊤ ⊤ (S.inv N (taskCode ℓ f a K)) := by
  iintro H
  iapply Sig.inv_alloc N (taskCode ℓ f a K)
  iapply Task.isTask_intro h $$ H

end Variable

end LantanaTest.Budget.HeapLang.Lib.Task

end
