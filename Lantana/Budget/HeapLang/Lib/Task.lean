/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Task
public import Lantana.Budget.HeapLang.Claims

/-! # Stored tasks, paid by units

The stored tasks of `Lantana.HeapLang.Task` whose runs are paid by a unit of a depth `d`: the runs
`Task.Budgeted.knownRuns G ℓt d f a K` are `Task.knownRuns` at the unit of `d`, so a run asks a
unit of `d` at the layer `ℓt` for each obligation of the bill (`Budget.unit_fuel`). `Task.isTask`
hides the measure, so a task paid by units is a task: `isTask`, `taskCode`, their meanings and
their laws are the original's. The runs paid by a unit are known from the first step of `f a` and
a specification of the reduct paid by a cost below `d`, by coinduction for a family of tasks, at
a generated knowledge that holds the runs of the family paid by units (`knownRuns_cofix`, from
`Sig.known_cofix_map_bupd_pure_step_triple`), and run from a unit (`knownRuns_run`).

## Main statements
`knownRuns`, `knownRuns_cofix`, `knownRuns_intro`, `knownRuns_run` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Task.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Iris.ProgramLogic.Language.Notation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.Measure

variable {S : Sig}

/-- The runs of the task `f a` that discharges `K`, as `G` holds them, paid by a unit of the depth
`d` at the layer `ℓt` for each obligation of the bill: `Task.knownRuns` at the unit of `d`. -/
abbrev knownRuns (G : S.Know) (ℓt : Layer) (d : Depth) (f a : Val) (K : OblIds) : S.iProp :=
  Task.knownRuns G ℓt d.unit f a K

variable {ℓt : Layer}

/-- The precondition of a run of a task that discharges `K`, as a code of the thread `j`. -/
private abbrev runPre (ℓt : Layer) (μ : Measure) (K D : OblIds) (p : Parent) (K' : OblIds)
    (j : ThreadId) : S.Code :=
  code(thKids j D ∗ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝)

/-- The precondition of a run of a task with the cost `κ` paid in place of fuel, as a code of the
thread `j`. -/
private abbrev runPaid (ℓt : Layer) (κ : Budget.Cost) (K D : OblIds) (p : Parent) (K' : OblIds)
    (j : ThreadId) : S.Code :=
  code(thKids j D ∗ thCarriers j D ∗ Budget.paid D ℓt κ ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝)

/-- The postcondition of a run of a task that discharges `K`, as a code of the thread `j`. -/
private abbrev runPost (K D : OblIds) (p : Parent) (K' : OblIds) (j : ThreadId) (_v : Val) :
    S.Code :=
  code(thKids j D ∗ thCarriers j D ∗ Par.kids p (K' \ K))

/-- The runs of a family of tasks paid by units of the depth `d` are known together, by
coinduction: each from the first step of `f x (a x)`, a pure step to `e' x`, and the specification
of `e' x` from the frame `R x`, paid by the cost `κ` below `d`, at every generated knowledge that
holds the runs of every task of the family from its frame, paid by units. The unit pays the step
and `κ`. -/
theorem knownRuns_cofix {α : Type _} {R : α → S.iProp} {f a : α → Val} {K : α → OblIds}
    {e' : α → Exp} {d : Depth} (κ : Budget.Cost) (hκ : κ.Below d)
    (h : ∀ (G : S.Know) [S.Generated G],
      (∀ x, R x ⊢ knownRuns G ℓt d (f x) (a x) (K x)) →
      ∀ (x : α) (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds),
      l{{ R x ∗ thKids i D ∗ thCarriers i D ∗ Budget.paid D ℓt κ ∗ Par.kids p K' ∗ ⌜K x ⊆ K'⌝ }}
        (e' x) @ G ; i ; ⊤
      l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ K x) }})
    (hstep : ∀ x, hl(v(&(f x)) v(&(a x))) -ᵖ-> e' x :=
      by exact fun _ => purePrimStep_of_pureExecCtx (by first | trivial | decide))
    (x : α) : R x ⊢ knownRuns S.known ℓt d (f x) (a x) (K x) := by
  unfold knownRuns Task.knownRuns
  refine forall_intro fun D => forall_intro fun p => forall_intro fun K' => ?_
  refine Sig.known_cofix_map_bupd_pure_step_triple (α := α × OblIds × Parent × OblIds)
    (R := fun y => R y.1) (E := fun _ => ⊤) (e := fun y => hl(v(&(f y.1)) v(&(a y.1))))
    (p := fun y => runPre ℓt d.unit (K y.1) y.2.1 y.2.2.1 y.2.2.2)
    (p' := fun y => runPaid ℓt (.seq (.steps 1) κ) (K y.1) y.2.1 y.2.2.1 y.2.2.2)
    (q := fun y => runPost (K y.1) y.2.1 y.2.2.1 y.2.2.2)
    (fun G _ y i => ?_) (fun G _ hself y C i {r g} => ?_) (fun y => hstep y.1) (x, D, p, K')
  · obtain ⟨x, D, p, K'⟩ := y
    dsimp only
    iintro ⟨HK, HD, HF, HP, %hK⟩
    ihave HF := (Budget.unit_fuel d).2 $$ HF
    imod Budget.pay (.seq (.steps 1) κ) ⟨trivial, hκ⟩ $$ HF with HF
    imodintro
    iframe HK HD HF HP
    ipureintro
    exact hK
  obtain ⟨x, D, p, K'⟩ := y
  dsimp only
  iintro %Φ ⟨HR, HK, HD, HF, HP, %hK⟩ HΦ
  icases (Budget.paid_seq _ _).1 $$ HF with ⟨HF1, HF⟩
  ihave HF1 := Budget.paid_steps 1 $$ HF1
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  have hruns : ∀ x, R x ⊢ knownRuns G ℓt d (f x) (a x) (K x) := fun x => by
    unfold knownRuns Task.knownRuns
    exact forall_intro fun D => forall_intro fun p => forall_intro fun K' => hself (x, D, p, K')
  iapply h G hruns x i D p K' C $$ %Φ [HT HR HK HD HF HP] HΦ
  iframe HT HR HK HD HF HP
  ipureintro
  exact hK

/-- The runs of a task paid by units of the depth `d` are known from the first step of `f a`, a
pure step to `e'`, and the specification of `e'` from the frame `R` at every generated knowledge,
paid by the cost `κ` below `d`. -/
theorem knownRuns_intro {R : S.iProp} {f a : Val} {K : OblIds} {e' : Exp} {d : Depth}
    (κ : Budget.Cost) (hκ : κ.Below d)
    (h : ∀ (G : S.Know) [S.Generated G] (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds),
      l{{ R ∗ thKids i D ∗ thCarriers i D ∗ Budget.paid D ℓt κ ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ }}
        e' @ G ; i ; ⊤
      l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ K) }})
    (hstep : hl(v(&f) v(&a)) -ᵖ-> e' :=
      by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ knownRuns S.known ℓt d f a K :=
  knownRuns_cofix (α := Unit) (R := fun _ => R) (f := fun _ => f) (a := fun _ => a)
    (K := fun _ => K) (e' := fun _ => e') κ hκ (fun G _ _ _ => h G) (fun _ => hstep) ()

/-- A task runs at `G` from its runs paid by units that `G` holds: the specification of `f a`
from a unit of `d` for each obligation of the bill, at every parent and context. -/
theorem knownRuns_run (G : S.Know) (ℓt : Layer) (d : Depth) (f a : Val) (K : OblIds)
    (i : ThreadId) (D : OblIds) (p : Parent) (K' : OblIds) :
    l{{ knownRuns G ℓt d f a K ∗ thKids i D ∗ thCarriers i D ∗ Budget.unit D ℓt d ∗
        Par.kids p K' ∗ ⌜K ⊆ K'⌝ }}
      hl(v(&f) v(&a)) @ G ; i ; ⊤
    l{{ (v : Val), RET v; thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ K) }} := by
  lwp_start
  iintro ⟨Hrun, HK, HD, HB, HP, %hK⟩ HΦ
  ihave HF := (Budget.unit_fuel d).1 $$ HB
  lwp_apply Task.knownRuns_run G ℓt d.unit f a K i D p K' $$ [$Hrun $HK $HD $HF $HP] with
    %v ⟨HT, HK, HD, HP⟩
  · ipureintro
    exact hK
  iapply HΦ
  iframe HT HK HD HP

end Lantana.HeapLang.Task.Budgeted

end
