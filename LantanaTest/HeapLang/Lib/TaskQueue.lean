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
* the guarantee of the handle, and release progress from it. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.TaskQueue
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TaskQueue
open Lantana.HeapLang.Flag (flagTk isFlag)
open Lantana.HeapLang.Task (knownRuns)
open Lantana.HeapLang.TicketLock (TicketInfo IntMap vLock releaseProgress)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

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

/-! ## The guarantee -/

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
