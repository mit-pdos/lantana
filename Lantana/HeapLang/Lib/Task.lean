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
generated knowledge (`knownRuns_intro`), or, for a task that stores itself or another task of its
family, by coinduction, where the specification of the reduct may use the runs of the family
(`knownRuns_cofix`). They hold at every generated knowledge (`knownRuns_le`, `isTask_le`), and
run at `G` as a specification of `f a` (`knownRuns_run`).

## Main statements
`knownRuns`, `knownRunsCode`, `isTask`, `taskCode`, `knownRuns_cofix`, `knownRuns_intro`,
`knownRuns_run`, `isTask_intro`, `isTask_le`, `isTask_mono` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Task
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Iris.ProgramLogic.Language.Notation
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.Measure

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

/-- The precondition of a run of a task that discharges `K`, as a code of the thread `j`. -/
private abbrev runPre (ℓt : Layer) (μ : Measure) (K D : OblIds) (p : Parent) (K' : OblIds)
    (j : ThreadId) : S.Code :=
  code(thKids j D ∗ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝)

/-- The postcondition of a run of a task that discharges `K`, as a code of the thread `j`. -/
private abbrev runPost (K D : OblIds) (p : Parent) (K' : OblIds) (j : ThreadId) (_v : Val) :
    S.Code :=
  code(thKids j D ∗ thCarriers j D ∗ Par.kids p (K' \ K))

/-- The runs of a family of tasks are known together, by coinduction: each from the first step of
`f x (a x)`, a pure step to `e' x`, and the specification of `e' x` from the frame `R x` at every
generated knowledge, which holds the runs of every task of the family from its frame. The step
costs one unit of the fuel of each obligation of the bill. -/
theorem knownRuns_cofix {α : Type _} {R : α → S.iProp} {f a : α → Val} {K : α → OblIds}
    {e' : α → Exp}
    (h : ∀ (G : S.Know) [S.Generated G],
      (∀ x, R x ⊢ knownRuns G ℓt (1 + μ) (f x) (a x) (K x)) →
      ∀ (x : α) (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds),
      l{{ R x ∗ thKids i D ∗ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗
          ⌜K x ⊆ K'⌝ }}
        (e' x) @ G ; i ; ⊤
      l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ K x) }})
    (hstep : ∀ x, hl(v(&(f x)) v(&(a x))) -ᵖ-> e' x :=
      by exact fun _ => purePrimStep_of_pureExecCtx (by first | trivial | decide))
    (x : α) : R x ⊢ knownRuns S.known ℓt (1 + μ) (f x) (a x) (K x) := by
  unfold knownRuns
  refine forall_intro fun D => forall_intro fun p => forall_intro fun K' => ?_
  refine Sig.known_cofix_map_pure_step_triple (α := α × OblIds × Parent × OblIds)
    (R := fun y => R y.1) (E := fun _ => ⊤) (e := fun y => hl(v(&(f y.1)) v(&(a y.1))))
    (p := fun y => runPre ℓt (1 + μ) (K y.1) y.2.1 y.2.2.1 y.2.2.2)
    (q := fun y => runPost (K y.1) y.2.1 y.2.2.1 y.2.2.2)
    (fun G _ hself y C i {r g} => ?_) (fun y => hstep y.1) (x, D, p, K')
  obtain ⟨x, D, p, K'⟩ := y
  dsimp only
  iintro %Φ ⟨HR, HK, HD, HF, HP, %hK⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF1, HF⟩
  ihave HF1 := Obl.fuels_init D 1 ℓt $$ HF1
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  have hruns : ∀ x, R x ⊢ knownRuns G ℓt (1 + μ) (f x) (a x) (K x) := fun x => by
    unfold knownRuns
    exact forall_intro fun D => forall_intro fun p => forall_intro fun K' => hself (x, D, p, K')
  iapply h G hruns x i D p K' C $$ %Φ [HT HR HK HD HF HP] HΦ
  iframe HT HR HK HD HF HP
  ipureintro
  exact hK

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
    R ⊢ knownRuns S.known ℓt (1 + μ) f a K :=
  knownRuns_cofix (α := Unit) (R := fun _ => R) (f := fun _ => f) (a := fun _ => a)
    (K := fun _ => K) (e' := fun _ => e') (fun G _ _ _ => h G) (fun _ => hstep) ()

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
