/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Flag
public import Lantana.HeapLang.Lib.TaskQueue

/-! # Tests of the task queue

* the programs `putTask`, `runTask`, `worker` and `init`;
* at a variable signature that has the queue's seven resources: the task `set x`, whose runs are
  known from the specification of the body of `Flag.set` (`Task.knownRuns_intro`), and a thread
  that makes a task queue and puts the task in it, from `init_spec` and `putTask_spec`;
* two providers on one queue: the task `submit`, which puts a given task, whose runs are known
  from that task as known and the fuel that `putTask` charges, with no coinduction
  (`submit_knownRuns`), and a thread that puts both `set x` and `submit` of `set y` into one
  queue (`providers_spec`);
* the code and the guarantee of the handle, and release progress from the guarantee. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.TaskQueue
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TaskQueue
open Lantana.HeapLang.Flag (flagTk isFlag)
open Lantana.HeapLang.Task (knownRuns)
open Lantana.HeapLang.TicketLock (TicketInfo IntMap vLock releaseProgress)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure

/-! ## The programs -/

example : putTask = hl_val(λ q f a, v(&Queue.enqueue) q (f, a)) := rfl

example : runTask = hl_val(λ q,
    match v(&Queue.dequeue) q with | none() => #() | some(fa) => (fst(fa)) (snd(fa))) := rfl

example : TaskQueue.worker = hl_val(rec loop q := v(&runTask) q; loop q) := rfl

example : TaskQueue.init = hl_val(λ _, let q := v(&Queue.init) #(); fork(v(&worker) q); q) :=
  rfl

/-! ## The task `set x` -/

section Task
variable {S : Sig}

/-- The runs of the task `set x` at the layer `0`, from the flag's token, the flag's obligation
`k` without children and the flag: after the β-step, the specification of the body. -/
theorem set_knownRuns : ∃ μ : Measure, ∀ (l : Loc) (k : OblId) (ℓf : Layer),
    flagTk l k ∗ oblKids k ∅ ∗ isFlag l k ℓf ⊢@{S.iProp}
      knownRuns S.known 0 (1 + μ) Flag.set hl_val(#l) {k} := by
  obtain ⟨μ, hbody⟩ := Flag.set_body_spec (S := S)
  refine ⟨μ, fun l k ℓf => ?_⟩
  unfold Flag.set
  refine Task.knownRuns_intro fun G _ i D p K' => ?_
  lwp_start
  iintro ⟨⟨Htk, Hkk, #Hflag⟩, HK, HD, HF, HP, %hK⟩ HΦ
  lwp_expr_simp
  lwp_apply hbody i D l k ℓf p K' $$ [$HD $HF $HP $Hkk $Htk $Hflag] with ⟨HT, HD, HP, -⟩
  · ipureintro
    exact hK _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
  iapply HΦ
  iframe HT HK HD
  iapply Par.kids_congr _ $$ HP
  intro z
  simp only [OblIds.mem_erase, Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_singleton]
  grind

end Task

/-! ## A client -/

/-- A client that makes a task queue and puts the task `set x` in it. -/
def client : Val := hl_val(λ x, let q := v(&TaskQueue.init) #(); v(&putTask) q v(&Flag.set) x)

/-- `λ a, putTask (fst (fst a)) (snd (fst a)) (snd a)`: the task that puts the task `f b` of its
argument `((q, f), b)` into the queue `q`. -/
def submit : Val := hl_val(λ a, v(&putTask) (fst(fst(a))) (snd(fst(a))) (snd(a)))

/-- The argument `((q, f), b)` of `submit`. -/
abbrev submitArg (ql f b : Val) : Val := hl_val(((&ql, &f), &b))

/-- Two providers on one queue: a thread that makes a task queue and puts into it the task
`set x` and the task `submit` of the task `set y`, which the worker puts back when it runs. -/
def providers : Val :=
  hl_val(λ x y, let q := v(&TaskQueue.init) #(); v(&putTask) q v(&Flag.set) x;
    v(&putTask) q v(&submit) ((q, v(&Flag.set)), y))

section Client
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The client, from `init_spec` and `putTask_spec`: the task queue is at a layer `ℓ ≥ 1`, above
the task's layer `0`, and the flag's obligation `k` leaves its parent `p` into the queue. -/
theorem client_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer), 1 ≤ ℓ →
    ∀ (l : Loc) (k : OblId) (ℓf : Layer) (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 1 μ) ∗ thKids i D ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        Obl.fuel k ℓ.succ.succ 1 ∗ flagTk l k ∗ oblKids k ∅ ∗ isFlag l k ℓf }}
      hl(v(&client) #l) @ S.known ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ Par.kids p (K \ {k}) }} := by
  obtain ⟨μs, hset⟩ := set_knownRuns (S := S)
  obtain ⟨μi, hinit⟩ := TaskQueue.init_spec (S := S)
  obtain ⟨μp, hput⟩ := putTask_spec (S := S)
  refine ⟨10 + μi + μp, fun i D ℓ hℓ l k ℓf p K => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HKi, HK, %hk, Fk, Htk, Hkk, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fp⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fi with Fi
  unfold client
  lwp_pures
  lwp_apply hinit S.known i D ℓ hℓ $$ [$HD $Fi $HKi] with %ql %γ ⟨HT, HD, HKi, #IQ⟩
  lwp_pures
  ihave Hrun := hset l k ℓf $$ [$Htk $Hkk $Hflag]
  ihave Htask := Task.isTask_intro (ℓ := ℓ) (Ordinal.lt_of_lt_of_le Ordinal.zero_lt_one hℓ) $$
    Hrun
  ihave Fk := (BigSepS.bigSepS_singleton (Φ := fun b => Obl.fuel b ℓ.succ.succ 1)).2 $$ Fk
  lwp_apply hput S.known i D ql Flag.set hl_val(#l) γ ℓ p K {k} $$
    [$HD $Fp $HKi $HK $Fk $Htask $IQ] with ⟨HT, HD, HKi, HK⟩
  · ipureintro
    exact fun z hz => (Iris.Std.LawfulSet.mem_singleton.1 hz) ▸ hk
  iapply HΦ
  iframe HT HD HKi HK

/-! ## Two providers on one queue -/

/-- The runs of the task `submit ((q, f), b)` at the layer `1`, below the queue's layer `ℓ`, from
the task `f b` as known, the queue, and the unit of fuel at the layer `ℓ + 2` that `putTask`
charges for each obligation of `K` it moves: after the β-step and the projections, `putTask_spec`
at the knowledge of the step, where the task is known too (`Task.isTask_le`). -/
theorem submit_knownRuns : ∃ μ : Measure, ∀ (ql : Val) (γ : Queue.QueueName) (ℓ : Layer)
    (f b : Val) (K : OblIds),
    Task.isTask S.known ℓ f b K ∗ isTaskQueue ql γ ℓ ∗ ([∗set] g ∈ K, Obl.fuel g ℓ.succ.succ 1)
      ⊢@{S.iProp} knownRuns S.known 1 μ submit (submitArg ql f b) K := by
  obtain ⟨μp, hput⟩ := putTask_spec (S := S)
  refine ⟨1 + (5 + μp), fun ql γ ℓ f b K => ?_⟩
  unfold submit
  refine Task.knownRuns_intro fun G _ i D p K' => ?_
  lwp_start
  iintro ⟨⟨Htask, #IQ, HFK⟩, HKi, HD, HF, HP, %hK⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Fp⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  ihave Htask := Task.isTask_le (G := G) $$ Htask
  lwp_expr_simp
  lwp_pures
  lwp_apply hput G i D ql f b γ ℓ p K' K $$ [$HD $Fp $HKi $HP $HFK $Htask $IQ] with
    ⟨HT, HD, HKi, HP⟩
  · ipureintro
    exact hK
  iapply HΦ
  iframe HT HKi HD HP

/-- The two providers, from `init_spec`, `putTask_spec` and the runs of `set x`, `set y` and
`submit`: the flags' obligations `k₁`, `k₂` leave their parent `p` into the queue at a layer
`ℓ > 1`; `k₂` pays `putTask` twice, once for `submit` and once for `set y`. -/
theorem providers_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer), 1 < ℓ →
    ∀ (l₁ l₂ : Loc) (k₁ k₂ : OblId) (ℓ₁ ℓ₂ : Layer) (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 1 μ) ∗ thKids i D ∗ Par.kids p K ∗
        ⌜k₁ ∈ K ∧ k₂ ∈ K ∧ k₁ ≠ k₂⌝ ∗ Obl.fuel k₁ ℓ.succ.succ 1 ∗ Obl.fuel k₂ ℓ.succ.succ 2 ∗
        flagTk l₁ k₁ ∗ oblKids k₁ ∅ ∗ isFlag l₁ k₁ ℓ₁ ∗ flagTk l₂ k₂ ∗ oblKids k₂ ∅ ∗
        isFlag l₂ k₂ ℓ₂ }}
      hl(v(&providers) #l₁ #l₂) @ S.known ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ Par.kids p ((K \ {k₁}) \ {k₂}) }} := by
  obtain ⟨μs, hset⟩ := set_knownRuns (S := S)
  obtain ⟨μb, hsub⟩ := submit_knownRuns (S := S)
  obtain ⟨μi, hinit⟩ := TaskQueue.init_spec (S := S)
  obtain ⟨μp, hput⟩ := putTask_spec (S := S)
  refine ⟨9 + μi + μp + μp, fun i D ℓ hℓ l₁ l₂ k₁ k₂ ℓ₁ ℓ₂ p K => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HKi, HK, %hk, Fk₁, Fk₂, Htk₁, Hkk₁, #Hf₁, Htk₂, Hkk₂, #Hf₂⟩ HΦ
  obtain ⟨hk₁, hk₂, hne⟩ := hk
  have hℓ1 : (1 : Layer) ≤ ℓ := Ordinal.le_of_lt hℓ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fp₂⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨Fs, Fp₁⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) _ (Ordinal.zero_le _) $$ Fi with Fi
  icases (Obl.fuel_add_nat k₂ _ (m₁ := 1) (m₂ := 1) rfl).1 $$ Fk₂ with ⟨Fk₂, Fk₂'⟩
  unfold providers
  lwp_pures
  lwp_apply hinit S.known i D ℓ hℓ1 $$ [$HD $Fi $HKi] with %ql %γ ⟨HT, HD, HKi, #IQ⟩
  lwp_pures
  ihave Hrun₁ := hset l₁ k₁ ℓ₁ $$ [$Htk₁ $Hkk₁ $Hf₁]
  ihave Htask₁ := Task.isTask_intro (ℓ := ℓ) (Ordinal.lt_of_lt_of_le Ordinal.zero_lt_one hℓ1) $$
    Hrun₁
  ihave Fk₁ := (BigSepS.bigSepS_singleton (Φ := fun b => Obl.fuel b ℓ.succ.succ 1)).2 $$ Fk₁
  lwp_apply hput S.known i D ql Flag.set hl_val(#l₁) γ ℓ p K {k₁} $$
    [$HD $Fp₁ $HKi $HK $Fk₁ $Htask₁ $IQ] with ⟨HT, HD, HKi, HK⟩
  · ipureintro
    exact fun z hz => (Iris.Std.LawfulSet.mem_singleton.1 hz) ▸ hk₁
  lwp_pures
  ihave Hrun₂ := hset l₂ k₂ ℓ₂ $$ [$Htk₂ $Hkk₂ $Hf₂]
  ihave Htask₂ := Task.isTask_intro (ℓ := ℓ) (Ordinal.lt_of_lt_of_le Ordinal.zero_lt_one hℓ1) $$
    Hrun₂
  ihave Fk₂ := (BigSepS.bigSepS_singleton (Φ := fun b => Obl.fuel b ℓ.succ.succ 1)).2 $$ Fk₂
  ihave Fk₂' := (BigSepS.bigSepS_singleton (Φ := fun b => Obl.fuel b ℓ.succ.succ 1)).2 $$ Fk₂'
  ihave Hrun := hsub ql γ ℓ Flag.set hl_val(#l₂) {k₂} $$ [$Htask₂ $IQ $Fk₂]
  ihave Htask := Task.isTask_intro (ℓ := ℓ) hℓ $$ Hrun
  lwp_apply hput S.known i D ql submit (submitArg ql Flag.set hl_val(#l₂)) γ ℓ p (K \ {k₁})
    {k₂} $$ [$HD $Fp₂ $HKi $HK $Fk₂' $Htask $IQ] with ⟨HT, HD, HKi, HK⟩
  · ipureintro
    intro z hz
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Iris.Std.LawfulSet.mem_diff.2
      ⟨hk₂, fun h => hne (Iris.Std.LawfulSet.mem_singleton.1 h).symm⟩
  iapply HΦ
  iframe HT HD HKi HK

/-! ## The code and the guarantee -/

/-- The handle is a code. -/
example (ql : Val) (γ : Queue.QueueName) (ℓ : Layer) :
    HasCode S.level (isTaskQueue (S := S) ql γ ℓ) :=
  inferInstance

/-- The guarantee of the handle. -/
example (ql : Val) (γ : Queue.QueueName) (ℓ : Layer) :
    ⊢ isTaskQueue (S := S) ql γ ℓ ⊨ₜ[2] taskQueueTrSpec ql :=
  GuarOfAt.guar_of

end Client

/-- The guarantee of a task queue is the queue's: its lock makes release progress. -/
example (ql : Val) (τ : Trace (EventCfg Exp State Empty)) (h : taskQueueTrSpec ql τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = Queue.vQueue lhptr ltptr (vLock next curr) ∧ releaseProgress next curr τ :=
  Queue.release_progress ql τ h

end LantanaTest.HeapLang.Lib.TaskQueue

end
