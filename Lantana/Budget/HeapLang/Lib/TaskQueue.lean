/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TaskQueue
public import Lantana.Budget.HeapLang.Lib.Queue
public import Lantana.Budget.HeapLang.Lib.Task

/-! # The task queue, paid by units

The specifications of `Lantana.HeapLang.TaskQueue` with a unit of a depth in place of fuel of a
measure. Each function has a depth (`putTaskDepth`, `runTaskDepth`, `workerDepth`, `initDepth`),
and a call is paid by one unit of it for each obligation of the bill of the thread, in fuel of a
layer `L`; `putTask` and `runTask` take their units above the lock's level `0`, as the queue's
`enqueue` and `dequeue` ask. The obligations of a task put in the queue each carry a seed at the
layer `ℓ.succ.succ`. `runTask` takes a seed at the queue's layer `ℓ` for each obligation of the
bill, which pays the units of a dequeued task at the task's layer below `ℓ`
(`Budget.seed_fund`). A fresh container that `dequeue` gives it carries a unit above
`runTaskDepth` and the depth that the caller chooses, which pays the container's part of the rest
of the body, its seed, and the unit that the worker's new inbox gives back. The worker's inbox
carries a unit of `workerDepth` at `ℓ`, which pays a pass and the inbox's seed; the inbox it gets
back carries the unit of the next pass. `init` makes the inbox with the gas of its part of the
rest of the body and the worker's unit. The programs, the elements, the handle and its guarantee
are the task queue's, and the tasks are `Task.isTask`.

## Main statements
`putTaskDepth`, `runTaskDepth`, `workerDepth`, `initDepth`, `putTask_spec`, `runTask_spec`,
`worker_spec`, `init_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TaskQueue.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.Queue (QueueName)
open Lantana.HeapLang.TicketLock (TicketInfo IntMap)
open Lantana.HeapLang.Task (isTask)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.Measure

/-! ## The depths -/

/-- The depth of `putTask`, which calls `enqueue`. -/
abbrev putTaskDepth : Depth := Depth.above [Queue.Budgeted.enqueueDepth]

/-- The depth of `runTask`, which calls `dequeue`; the task runs with the seeds of the bill. -/
abbrev runTaskDepth : Depth := Depth.above [Queue.Budgeted.dequeueDepth]

/-- The depth of a pass of `worker`, which calls `runTask`. -/
abbrev workerDepth : Depth := Depth.above [runTaskDepth]

/-- The depth of `init`, which calls `Queue.init`; the worker it forks is paid by its inbox. -/
abbrev initDepth : Depth := Depth.above [Queue.Budgeted.initDepth]

/-! ## The fresh containers of `runTask` -/

section Containers
variable {S : Sig}

/-- What `runTask` takes from the unit of a fresh container `k` that `dequeue` gives it, of a
depth above `runTaskDepth` and the depth `d` that the caller chooses: the gas of the container's
part of the rest of the body, at the depth of the thread's gas, the seed of its part in the run of
a task, and the caller's unit. -/
private theorem container_unit (k : OblId) (ℓ : Layer) (d : Depth) :
    Budget.unit {k} ℓ (Depth.above [runTaskDepth, d]) ⊢@{S.iProp}
      |==> (Budget.gas {k} ℓ (Depth.inner [Queue.Budgeted.dequeueDepth]) ℵ ∗
        Budget.seed {k} ℓ ∗ Budget.unit {k} ℓ d) := by
  iintro HB
  imod Budget.pay (.seq (.call runTaskDepth) (.seq (.steps 1) (.call d)))
    ⟨by depth_lt, trivial, by depth_lt⟩ $$ HB with HB
  icases (Budget.paid_seq _ _).1 $$ HB with ⟨HB, HP⟩
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HS, HU⟩
  ihave HB := (Budget.paid_call _).1 $$ HB
  imod Budget.enter $$ HB with HGas
  imodintro
  iframe HGas
  isplitl [HS]
  · iapply (Budget.paid_steps_one).1 $$ HS
  iapply (Budget.paid_call _).1 $$ HU

end Containers

/-! ## The specifications -/

section Specs
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- Putting the task `f a` at the knowledge `G`: its obligations `B`, children of `p`, move into
the queue, each paying a seed at the layer `ℓ.succ.succ`. The call is paid by a unit of
`putTaskDepth` for each obligation of the bill `D` of the thread, in fuel of a layer `L` above the
lock's level `0`. -/
theorem putTask_spec (L : Layer) (h : 0 < L) (G : S.Know) (i : ThreadId) (D : OblIds)
    (ql f a : Val) (γ : QueueName) (ℓ : Layer) (p : Parent) (K B : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L putTaskDepth ∗ thKids i D ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
        Budget.seed B ℓ.succ.succ ∗ isTask G ℓ f a B ∗ isTaskQueue ql γ ℓ }}
      hl(v(&putTask) v(&ql) v(&f) v(&a)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ Par.kids p (K \ B) }} := by
  lwp_start
  iintro ⟨HD, HB, HKi, HK, %hBK, HFB, Htask, #IQ⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold putTask
  gas_pures
  gas_unit HB : Queue.Budgeted.enqueueDepth
  lwp_apply Queue.Budgeted.enqueue_spec L h G i D ql hl_val((&f, &a)) γ ℓ (taskElem ℓ) p K B $$
      [$HD $HB $HKi $HK $HFB $IQ Htask] with ⟨HT, HD, HKi, HK⟩
  · isplitr
    · ipureintro
      exact hBK
    iexists f, a
    iframe Htask
    ipureintro
    rfl
  iapply HΦ
  iframe HT HD HKi HK

/-- Running a task, if any, at the knowledge `G`: the dequeued task runs by its runs that `G`
holds, with the seeds at the queue's layer `ℓ` of the obligations of the thread's bill, which pay
the task's units at its layer below `ℓ`; then its container is discharged. The worker (`b = true`)
renews its inbox, which carries a unit of the depth `d` that the caller chooses. The call is paid
by a unit of `runTaskDepth` for each obligation of the bill `D`, in fuel of a layer `L` above the
lock's level `0`. -/
theorem runTask_spec (L : Layer) (h : 0 < L) (G : S.Know) (i : ThreadId) (D : OblIds) (ql : Val)
    (γ : QueueName) (ℓ : Layer) (d : Depth) (b : Bool) (wg : OblId) :
    l{{ thCarriers i D ∗ Budget.unit D L runTaskDepth ∗ Budget.seed D ℓ ∗ thKids i D ∗
        (if b then Queue.worker γ wg else emp) ∗ isTaskQueue ql γ ℓ }}
      hl(v(&runTask) v(&ql)) @ G ; i ; ⊤
    l{{ (v : Val), RET v; if b then iprop(∃ ng : OblId, thKids i (D.insert ng) ∗
          thCarriers i (D.insert ng) ∗ ⌜ng ∉ D⌝ ∗ Queue.worker γ ng ∗ oblKids wg ∅ ∗
          Obl.assigned wg 1 ∗ Budget.unit {ng} ℓ d)
        else iprop(thKids i D ∗ thCarriers i D) }} := by
  lwp_start
  iintro ⟨HD, HB, HS, HKi, HW, #IQ⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold runTask
  gas_pures
  gas_unit HB : Queue.Budgeted.dequeueDepth
  lwp_apply Queue.Budgeted.dequeue_spec L h G i D ql γ ℓ (taskElem ℓ)
      (Depth.above [runTaskDepth, d]) b wg $$ [$HD $HB $HKi $HW $IQ] with %x ⟨HT, Hx⟩
  ihave %hx := Queue.Budgeted.dequeueRes_cases _ _ _ _ _ _ _ _ x $$ Hx
  rcases hx with rfl | ⟨v, rfl⟩
  · cases b with
    | false =>
      simp only [Queue.Budgeted.dequeueRes, Bool.false_eq_true, ↓reduceIte]
      icases Hx with ⟨HKi, HD⟩
      gas_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT HKi HD
    | true =>
      simp only [Queue.Budgeted.dequeueRes, ↓reduceIte]
      icases Hx with ⟨%ng, HKi, HD, %hng, HW, Kwg, Awg, Fng⟩
      imod container_unit ng ℓ d $$ Fng with ⟨HGng, -, Fng⟩
      gas_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT
      iexists ng
      iframe HKi HD HW Kwg Awg Fng
      ipureintro
      exact hng
  · simp only [Queue.Budgeted.dequeueRes]
    icases Hx with ⟨%g, %B, ⟨%f, %a, %hv, Htask⟩, Kg, Ag, Fg, %hg, Hb⟩
    subst hv
    unfold isTask
    icases Htask with ⟨%ℓt, %hlt, %μt, Hrun⟩
    imod container_unit g ℓ d $$ Fg with ⟨HGg, Sg, -⟩
    imod Budget.seed_fund hlt μt $$ HS with Ft
    imod Budget.seed_fund hlt μt $$ Sg with Fgt
    ihave Ft := Budget.fund_insert g D μt $$ Fgt Ft
    have hgg : g ∈ D.insert g := OblIds.mem_insert.2 (.inl rfl)
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hb with ⟨HKi, HD⟩
      gas_pures
      ihave Ft := (Budget.fund_fuel μt).1 $$ Ft
      iapply Sig.glwp_mupd
      lwp_apply Task.knownRuns_run G ℓt μt f a B i (D.insert g) (.obl g) B $$
        [$Hrun $HKi $HD $Ft $Kg] with %v ⟨HT, HKi, HD, Kg⟩
      · ipureintro
        exact fun _ h => h
      imod Obl.discharge_leaf ⊤ (.thread i) (D.insert g) g hgg $$ HKi [Kg] Ag with ⟨HKi, #Dg⟩
      · iapply Par.kids_congr _ $$ Kg
        intro z
        simp
      imod Th.carriers_erase_discharged ⊤ i (D.insert g) g $$ HD Dg with HD
      have hD : ∀ z, z ∈ (D.insert g).erase g ↔ z ∈ D := fun z => by
        simp only [OblIds.mem_erase, OblIds.mem_insert]
        grind
      imodintro
      iapply HΦ
      iframe HT
      isplitl [HKi]
      · iapply Par.kids_congr hD $$ HKi
      · iapply Th.carriers_congr hD $$ HD
    | true =>
      simp only [↓reduceIte]
      icases Hb with ⟨%ng, HKi, HD, %⟨hng, hgn⟩, HW, Kwg, Awg, Fng⟩
      imod container_unit ng ℓ d $$ Fng with ⟨HGng, Sng, Fng⟩
      imod Budget.seed_fund hlt μt $$ Sng with Fngt
      ihave Ft := Budget.fund_insert ng (D.insert g) μt $$ Fngt Ft
      gas_pures
      ihave Ft := (Budget.fund_fuel μt).1 $$ Ft
      iapply Sig.glwp_mupd
      lwp_apply Task.knownRuns_run G ℓt μt f a B i ((D.insert g).insert ng) (.obl g) B $$
        [$Hrun $HKi $HD $Ft $Kg] with %v ⟨HT, HKi, HD, Kg⟩
      · ipureintro
        exact fun _ h => h
      imod Obl.discharge_leaf ⊤ (.thread i) ((D.insert g).insert ng) g
        (OblIds.mem_insert.2 (.inr hgg)) $$ HKi [Kg] Ag with ⟨HKi, #Dg⟩
      · iapply Par.kids_congr _ $$ Kg
        intro z
        simp
      imod Th.carriers_erase_discharged ⊤ i ((D.insert g).insert ng) g $$ HD Dg with HD
      have hD : ∀ z, z ∈ ((D.insert g).insert ng).erase g ↔ z ∈ D.insert ng := fun z => by
        simp only [OblIds.mem_erase, OblIds.mem_insert]
        grind
      imodintro
      iapply HΦ
      iframe HT
      iexists ng
      iframe HW Kwg Awg Fng
      isplitl [HKi]
      · iapply Par.kids_congr hD $$ HKi
      isplitl [HD]
      · iapply Th.carriers_congr hD $$ HD
      ipureintro
      exact hng

/-- The worker runs tasks for ever at the knowledge `G`: it never returns. With its inbox `g`
(`b = true`), at the queue's layer `ℓ ≥ 1`, each pass is paid by a unit of `workerDepth` of the
inbox, which pays the call of `runTask` and the seed of the inbox, and the renewed inbox carries
the unit of the next pass; without (`D = ∅`), the passes cost nothing. By coinduction. -/
theorem worker_spec (G : S.Know) (i : ThreadId) (D : OblIds) (ql : Val) (γ : QueueName)
    (ℓ : Layer) (b : Bool) :
    l{{ thCarriers i D ∗ thKids i D ∗
        (if b then iprop(∃ g : OblId, ⌜D = {g} ∧ 1 ≤ ℓ⌝ ∗ Budget.unit {g} ℓ workerDepth ∗
            Queue.worker γ g)
          else iprop(⌜D = ∅⌝)) ∗ isTaskQueue ql γ ℓ }}
      hl(v(&worker) v(&ql)) @ G ; i ; ⊤
    l{{ (v : Val), RET v; False }} := by
  lwp_start
  iintro ⟨HD, HKi, HW, #IQ⟩ HΦ
  cases b with
  | true =>
    simp only [↓reduceIte]
    icases HW with ⟨%g, %⟨hD, hℓ⟩, HB, Wk⟩
    subst hD
    have hℓ0 : (0 : Layer) < ℓ := Ordinal.lt_of_lt_of_le Ordinal.zero_lt_one hℓ
    lwp_cofix as IH generalizing %g
    imod Budget.enter_keep (d := runTaskDepth) (by depth_lt) $$ HB with ⟨HB, HGas⟩
    unfold worker
    gas_step
    gas_unit HS
    imod Budget.unit_seed $$ HS with HS
    lwp_apply runTask_spec ℓ hℓ0 G i {g} ql γ ℓ (Depth.above [workerDepth]) true g $$
      [$HD $HB $HS $HKi $IQ Wk] with %v Hv
    · iexact Wk
    icases Hv with ⟨HT, %ng, HKi, HD, %hng, Wk, Kg, Ag, HB⟩
    imod Obl.discharge_leaf ⊤ (.thread i) (({g} : OblIds).insert ng) g
      (OblIds.mem_insert.2 (.inr (Iris.Std.LawfulSet.mem_singleton.2 rfl))) $$ HKi Kg Ag with
      ⟨HKi, #Dg⟩
    imod Th.carriers_erase_discharged ⊤ i (({g} : OblIds).insert ng) g $$ HD Dg with HD
    have hng' : ∀ z, z ∈ (({g} : OblIds).insert ng).erase g ↔ z ∈ ({ng} : OblIds) := by
      intro z
      rw [OblIds.mem_erase, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton,
        Iris.Std.LawfulSet.mem_singleton]
      rw [Iris.Std.LawfulSet.mem_singleton] at hng
      exact ⟨fun ⟨h₁, h₂⟩ => h₂.resolve_right h₁, fun h => ⟨h ▸ hng, .inl h⟩⟩
    ihave HKi := Par.kids_congr hng' $$ HKi
    ihave HD := Th.carriers_congr hng' $$ HD
    iclear HGas
    imod Budget.enter_keep (d := workerDepth) (by depth_lt) $$ HB with ⟨HB, HGas⟩
    gas_step
    gas_step
    iapply IH $$ %ng HT HD HKi HΦ HB Wk
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases HW with %hD
    subst hD
    lwp_cofix as IH
    ihave ∗HB := Budget.unit_empty 1 workerDepth
    imod Budget.enter_keep (d := runTaskDepth) (by depth_lt) $$ HB with ⟨HB, HGas⟩
    ihave HS := (Budget.paid_empty ℓ (.steps 1)).trans (Budget.paid_steps_one).1
    unfold worker
    gas_step
    lwp_apply runTask_spec 1 Ordinal.zero_lt_one G i ∅ ql γ ℓ 0 false 0 $$
      [$HD $HB $HS $HKi $IQ] with %v ⟨HT, HKi, HD⟩
    · iempintro
    gas_step
    gas_step
    iapply IH $$ HT HD HKi HΦ

/-- Making a task queue at the layer `ℓ ≥ 1` at the knowledge `G`: the queue, whose invariant is
installed with the worker's inbox at the layer `ℓ`, made a child of the thread for the time of the
fork, which moves it to the worker. The inbox carries the gas of its part of the rest of the body
and the worker's unit. The call is paid by a unit of `initDepth` for each obligation of the bill
`D` of the thread, in fuel of any layer `L`. -/
theorem init_spec (L : Layer) (G : S.Know) (i : ThreadId) (D : OblIds) (ℓ : Layer) (hℓ : 1 ≤ ℓ) :
    l{{ thCarriers i D ∗ Budget.unit D L initDepth ∗ thKids i D }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (ql : Val) (γ : QueueName), RET ql; thCarriers i D ∗ thKids i D ∗
        isTaskQueue ql γ ℓ }} := by
  lwp_start
  iintro ⟨HD, HB, HKi⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_pures
  gas_unit HB : Queue.Budgeted.initDepth
  lwp_apply Queue.Budgeted.init_spec L G i D $$ [$HD $HB] with %ql %γ ⟨HT, HD, Hmk⟩
  imod Hmk $$ %⊤ %(taskElem ℓ) [] with Hq
  · ipureintro
    solve_ndisj
  imod Budget.new_paid ⊤ (.thread i) D D ℓ
      (.seq (.gas (Depth.inner [Queue.Budgeted.initDepth])) (.call workerDepth)) $$ [] HKi HD with
    ⟨%gj, %hgj, HKi, HD, Kgj, Agj, -, Pgj, #Wgj⟩
  · iapply Par.le_thread
  imod Queue.isQueue_initialize ql γ ℓ (taskElem ℓ) gj $$ Hq Kgj Wgj Agj with ⟨#IQ, Wk⟩
  icases (Budget.paid_seq _ _).1 $$ Pgj with ⟨HGj, HBj⟩
  ihave HGj := (Budget.paid_gas _).1 $$ HGj
  ihave HBj := (Budget.paid_call _).1 $$ HBj
  gas_pures
  have hsub : ({gj} : OblIds) ⊆ D.insert gj := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  gas_unit HU at 0
  imod Budget.unit_fork_step hsub _ $$ HU with ⟨HF, Hmv⟩
  lwp_fork {gj} $$ [HBj Wk]
  · iintro %j HTj HAj HKj HDj
    lwp_apply worker_spec G j {gj} ql γ ℓ true $$ [$HDj $HKj $IQ HBj Wk] with %v ⟨-, Hf⟩
    · iexists gj
      iframe HBj Wk
      ipureintro
      exact ⟨rfl, hℓ⟩
    iexfalso
    iexact Hf
  have hfork : ∀ z, z ∈ D.insert gj \ {gj} ↔ z ∈ D := fun z => by
    rw [Iris.Std.LawfulSet.mem_diff, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton]
    exact ⟨fun ⟨h₁, h₂⟩ => h₁.resolve_left h₂, fun h => ⟨.inr h, fun e => hgj (e ▸ h)⟩⟩
  ihave HD := Th.carriers_congr hfork $$ HD
  ihave HKi := Par.kids_congr hfork $$ HKi
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HKi IQ

end Specs

end Lantana.HeapLang.TaskQueue.Budgeted

end
