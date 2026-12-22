/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.Flag
public import Lantana.Budget.HeapLang.Lib.TaskQueue
public import Lantana.HeapLang.Sig.Standard

/-! # Tests of the task queue paid by units

At a variable signature that has the queue's seven resources:
* the task `set x`, whose runs are paid by units of the depth of `Flag.set`, known from its β-step
  and the specification of the body of `Flag.set` paid by units
  (`Task.Budgeted.knownRuns_intro`), and a task by the original's law (`Task.isTask_intro`);
* a client with a depth of its own above those of `init` and `putTask`, whose calls are paid by
  `gas_unit` and applied by `lwp_apply` from `TaskQueue.Budgeted.init_spec` and `putTask_spec`: it
  makes a task queue and puts the task `set x` in it, the flag's obligation paying its move into
  the queue with its seed; it is checked at a closed signature with the queue's resources.

The programs, the code and the guarantee of the handle and the properties of the runs are the
task queue's, tested with it. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.TaskQueue
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.TaskQueue
open Lantana.HeapLang.Flag (flagTk isFlag)
open Lantana.HeapLang.TicketLock (TicketInfo IntMap)
open Ordinals (Ordinal)
open scoped Lantana.Sig

/-! ## The task `set x` -/

section Task
variable {S : Sig}

/-- The runs of the task `set x` at the layer `0`, paid by units of the depth of `Flag.set`, from
the flag's token, the flag's obligation `k` without children and the flag: after the β-step, the
specification of the body, paid by a unit of its depth. -/
theorem set_knownRuns (l : Loc) (k : OblId) (ℓf : Layer) :
    flagTk l k ∗ oblKids k ∅ ∗ isFlag l k ℓf ⊢@{S.iProp}
      Task.Budgeted.knownRuns S.known 0 Flag.Budgeted.setDepth Flag.set hl_val(#l) {k} := by
  unfold Flag.set
  refine Task.Budgeted.knownRuns_intro (.call Flag.Budgeted.setBodyDepth) (by depth_lt)
    fun G _ i D p K' => ?_
  lwp_start
  iintro ⟨⟨Htk, Hkk, #Hflag⟩, HK, HD, HB, HP, %hK⟩ HΦ
  ihave HB := (Budget.paid_call _).1 $$ HB
  lwp_expr_simp
  lwp_apply Flag.Budgeted.set_body_spec 0 i D l k ℓf p K' $$ [$HD $HB $HP $Hkk $Htk $Hflag] with
    ⟨HT, HD, HP, -⟩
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

/-- The depth of `client`, above those of `init` and `putTask`. -/
abbrev clientDepth : Depth := Depth.above [Budgeted.initDepth, Budgeted.putTaskDepth]

section Client
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The client, from `TaskQueue.Budgeted.init_spec` and `putTask_spec`, paid by a unit of its
depth at a layer `L` above the lock's level `0`: the task queue is at a layer `ℓ ≥ 1`, above the
task's layer `0`, and the flag's obligation `k` leaves its parent `p` into the queue with its
seed. -/
theorem client_spec (L : Layer) (h : 0 < L) (i : ThreadId) (D : OblIds) (ℓ : Layer) (hℓ : 1 ≤ ℓ)
    (l : Loc) (k : OblId) (ℓf : Layer) (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L clientDepth ∗ thKids i D ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
        Budget.seed {k} ℓ.succ.succ ∗ flagTk l k ∗ oblKids k ∅ ∗ isFlag l k ℓf }}
      hl(v(&client) #l) @ S.known ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ Par.kids p (K \ {k}) }} := by
  lwp_start
  iintro ⟨HD, HB, HKi, HK, %hk, Fk, Htk, Hkk, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold client
  gas_pures
  gas_unit HB : Budgeted.initDepth
  lwp_apply Budgeted.init_spec L S.known i D ℓ hℓ $$ [$HD $HB $HKi] with
    %ql %γ ⟨HT, HD, HKi, #IQ⟩
  gas_pures
  ihave Hrun := set_knownRuns l k ℓf $$ [$Htk $Hkk $Hflag]
  ihave Htask := Task.isTask_intro (ℓ := ℓ) (Ordinal.lt_of_lt_of_le Ordinal.zero_lt_one hℓ) $$
    Hrun
  gas_unit HB : Budgeted.putTaskDepth
  lwp_apply Budgeted.putTask_spec L h S.known i D ql Flag.set hl_val(#l) γ ℓ p K {k} $$
    [$HD $HB $HKi $HK $Fk $Htask $IQ] with ⟨HT, HD, HKi, HK⟩
  · ipureintro
    exact fun z hz => (Iris.Std.LawfulSet.mem_singleton.1 hz) ▸ hk
  iapply HΦ
  iframe HT HD HKi HK

end Client

/-- A signature with the queue's resources: those over data in `Type` in `ExtRes`, those over
layers in `ExtRes₁`. -/
abbrev taskQueueSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int (Option OblId) IntMap) × GenMap (GhostVarR Int) ×
      GenMap (GhostVarR Unit) × GenMap (GhostVarR (List (Val × OblIds))) ×
      GenMap (GhostVarR OblId))
    (ExtRes₁ := GenMap (GhostMapR Int TicketInfo IntMap) × GenMap LockLevelR)

/-- The client at a closed signature: its resource classes are met. -/
example := client_spec (S := taskQueueSig)

end LantanaTest.Budget.HeapLang.Lib.TaskQueue

end
