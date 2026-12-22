/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.FlagSpec
public import Lantana.HeapLang.Lib.TaskQueue
public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Standard

/-! # A client of the task queue: a reentrant task

The client of §7.3 of the paper: the main thread makes a task queue and a flag, picks a number
`n`, and runs the task `decrReentrant ((q, x), n)`, which puts itself back into the queue `n`
times and then sets the flag; the main thread waits on the flag and returns `1`. The client is
stated over any flag (`FlagSpec`), so the client over the stable flag
(`Lantana.HeapLang.Examples.TaskQueueFlagStableClient`) reuses it.

The runs of the task at every argument are known together, by coinduction on their claims
(`decrReentrant_spec`): at `n > 0` the task puts itself at `n - 1`, whose runs the hypothesis of
the coinduction gives at the knowledge of the step. Each run holds the resources of its argument
(`decrRes`), among them the fuel of the flag's obligation `k`, `n` units at its layer: the measure
of a stored task is fixed outside its code, so the reentrancy is paid by `k`. Its fuel is made
`ℵ` before `n` is chosen, lowered to `n` once it is known, and each re-enqueue pays one unit.

## Main statements
`decrReentrant_spec`, `main_spec`, `main_pre`, `gMain_of_isBehavior`, `adequacy`,
`safety_adequacy`, `liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueueClient
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (isFlagTr v1)
open Lantana.HeapLang.Queue (QueueName)
open Lantana.HeapLang.TaskQueue (isTaskQueue taskQueueTrSpec)
open Lantana.HeapLang.Task (knownRuns isTask)
open Lantana.HeapLang.TicketLock (TicketInfo IntMap releaseProgress)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The programs -/

/-- `rec f a := let q := fst (fst a); let x := snd (fst a); let n := snd a;
if n ≤ 0 then Flag.set x else TaskQueue.putTask q f ((q, x), n - 1)`. -/
def decrReentrant : Val :=
  hl_val(rec f a :=
    let q := fst(fst(a));
    let x := snd(fst(a));
    let n := snd(a);
    if n ≤ #0 then v(&Flag.set) x else v(&TaskQueue.putTask) q f ((q, x), n - #1))

/-- `λ _, let q := TaskQueue.init (); let x := Flag.init (); let n := chooseNat ();
decrReentrant ((q, x), n); let r := Flag.wait x; r`. -/
def main : Val :=
  hl_val(λ _,
    let q := v(&TaskQueue.init) #();
    let x := v(&Flag.init) #();
    let n := chooseNat();
    v(&decrReentrant) ((q, x), n);
    let r := v(&Flag.wait) x;
    r)

/-- The argument `((q, x), n)` of the task. -/
abbrev vArg (ql : Val) (x : Loc) (n : Int) : Val := hl_val(((&ql, #x), #n))

/-- The namespace of the main thread's commitment to return. -/
abbrev returnN : Namespace := nroot.@"return"

/-- The namespace of the main thread's commitment to make a flag and a task queue. -/
abbrev flagN : Namespace := nroot.@"task_queue_client_flag"

/-- The layer of the task queue. -/
abbrev ℓq : Layer := 2

/-- The layer of the flag's obligation, which pays each re-enqueue. -/
abbrev ℓf : Layer := ℓq.succ.succ

/-! ## The task -/

section Task
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)} (F : FlagSpec S flagTr tokenTr)

/-- The precondition of a run of a task that discharges `K`, as in `Task.knownRuns`. -/
abbrev runPre (μ : Measure) (K D : OblIds) (p : Parent) (K' : OblIds) (i : ThreadId) : S.Code :=
  code(thKids i D ∗ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 1 μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝)

/-- The postcondition of a run of a task that discharges `K`, as in `Task.knownRuns`. -/
abbrev runPost (K D : OblIds) (p : Parent) (K' : OblIds) (i : ThreadId) (_v : Val) : S.Code :=
  code(thKids i D ∗ thCarriers i D ∗ Par.kids p (K' \ K))

/-- What a run of the task at `n` holds: `n` units of fuel of the flag's obligation `k` at the
layer `ℓf`, the flag's token, `k` without children, the flag, and the task queue. -/
abbrev decrRes (ql : Val) (γ : QueueName) (x : Loc) (k : OblId) (n : Int) : S.iProp :=
  iprop(Obl.fuel k ℓf (n.toNat : Measure) ∗ F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf ∗
    isTaskQueue ql γ ℓq)

/-- The runs of the task at every argument, at the layer `1` below the queue's, known together
by coinduction from the resources of their arguments: after the β-step and the pure steps, at
`n ≤ 0` the task sets the flag, discharging `k`; at `n > 0` it puts itself at `n - 1`, moving `k`
into the queue at the price of one of its `n` units of fuel, with the runs at `n - 1` that the
hypothesis of the coinduction gives from the rest. -/
theorem decrReentrant_spec : ∃ μ : Measure, ∀ (ql : Val) (γ : QueueName) (x : Loc) (k : OblId)
    (n : Int), decrRes F ql γ x k n ⊢ knownRuns S.known 1 μ decrReentrant (vArg ql x n) {k} := by
  obtain ⟨μs, hset⟩ := F.set_spec
  obtain ⟨μp, hput⟩ := TaskQueue.putTask_spec (S := S)
  refine ⟨1 + (20 + μs + μp), fun ql γ x k n => ?_⟩
  unfold knownRuns
  refine forall_intro fun D => forall_intro fun p => forall_intro fun K' => ?_
  refine Sig.known_cofix_map_pure_step_triple (α := Int × OblIds × Parent × OblIds)
    (R := fun j => decrRes F ql γ x k j.1) (E := fun _ => ⊤)
    (e := fun j => hl(v(&decrReentrant) v(&(vArg ql x j.1))))
    (p := fun j => runPre (1 + (20 + μs + μp)) {k} j.2.1 j.2.2.1 j.2.2.2)
    (q := fun j => runPost {k} j.2.1 j.2.2.1 j.2.2.2)
    (fun G _ hself j C i {r g} => ?_)
    (fun _ => by unfold decrReentrant; exact purePrimStep_of_pureExecCtx trivial) (n, D, p, K')
  obtain ⟨n, D, p, K'⟩ := j
  dsimp only
  iintro %Φ ⟨⟨Fk, Htk, Kk, #Hflag, #IQ⟩, HKi, HD, HF, HP, %hK⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF1, HF⟩
  ihave HF1 := Obl.fuels_init D 1 1 $$ HF1
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Fp⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Fs⟩
  ihave HF := Obl.fuels_init D 20 1 $$ HF
  lwp_expr_simp
  lwp_pures
  by_cases hn : n ≤ 0
  · rw [decide_eq_true hn]
    lwp_pures
    imod Obl.fuel_layer_mono_set D (ℓ₁ := 0) μs (Ordinal.zero_le _) $$ Fs with Fs
    lwp_apply hset i D x k ℓf p K' $$ [$HD $Fs $HP $Kk $Htk $Hflag] with ⟨HT, HD, HP, -⟩
    · ipureintro
      exact hK _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
    iapply HΦ
    iframe HT HKi HD
    rw [← OblIds.erase_eq_diff]
    iexact HP
  rw [decide_eq_false hn]
  lwp_pures
  have hn' : n.toNat = 1 + (n - 1).toNat := by omega
  icases (Obl.fuel_add_nat k ℓf hn').1 $$ Fk with ⟨Fk1, Fk⟩
  ihave Hrun : knownRuns G 1 (1 + (20 + μs + μp)) decrReentrant (vArg ql x (n - 1)) {k} $$
    [Fk Htk Kk]
  · unfold knownRuns
    iintro %D₁ %p₁ %K₁
    iapply hself (n - 1, D₁, p₁, K₁)
    dsimp only [decrRes]
    iframe Fk Htk Kk Hflag IQ
  ihave Htask := Task.isTask_intro (ℓ := ℓq) (Ordinal.ofNat_lt_ofNat_iff.mpr (by decide)) $$ Hrun
  ihave Fk1 := (BigSepS.bigSepS_singleton (Φ := fun b => Obl.fuel b ℓf 1)).2 $$ Fk1
  rw [← decrReentrant.eq_def]
  lwp_apply hput G i D ql decrReentrant (vArg ql x (n - 1)) γ ℓq p K' {k} $$
    [$HD $Fp $HKi $HP $Fk1 $Htask $IQ] with ⟨HT, HD, HKi, HP⟩
  · ipureintro
    exact hK
  iapply HΦ
  iframe HT HKi HD HP

end Task

end Lantana.HeapLang.Examples.TaskQueueClient

end
