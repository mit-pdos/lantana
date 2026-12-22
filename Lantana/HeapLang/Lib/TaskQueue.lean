/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Queue
public import Lantana.HeapLang.Lib.Task

/-! # The task queue

A queue (`Lantana.HeapLang.Queue`) of tasks `(f, a)` with `putTask`, `runTask`, and a worker
thread, forked by `init`, that runs `runTask` forever. An element is the code of a task below the
queue's layer (`taskElem`, from `Task.taskCode`), so that a dequeued task is read at the knowledge
of the thread that runs it, and runs there by its known runs (`Task.knownRuns_run`). A task runs
with one unit of fuel at the queue's layer for each obligation of the thread's bill, lifted to the
task's layer, and its container is discharged after it. The worker renews its inbox on every pass,
by coinduction. The guarantee of a task queue is the queue's.

## Main statements
`isTaskQueue`, `guar_isTaskQueue`, `putTask_spec`, `runTask_spec`, `worker_spec`, `init_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TaskQueue
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.Queue (QueueName isQueue queueTrSpec dequeueRes)
open Lantana.HeapLang.TicketLock (TicketInfo IntMap)
open Lantana.HeapLang.Task (isTask taskCode)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The programs -/

/-- `λ q f a, enqueue q (f, a)`. -/
def putTask : Val := hl_val(λ q f a, v(&Queue.enqueue) q (f, a))

/-- `λ q, match dequeue q with none => () | some fa => (fst fa) (snd fa)`. -/
def runTask : Val :=
  hl_val(λ q, match v(&Queue.dequeue) q with | none() => #() | some(fa) => (fst(fa)) (snd(fa)))

/-- `rec loop q := runTask q; loop q`. -/
def worker : Val := hl_val(rec loop q := v(&runTask) q; loop q)

/-- `λ _, let q := Queue.init (); fork (worker q); q`. -/
def init : Val := hl_val(λ _, let q := v(&Queue.init) #(); fork(v(&worker) q); q)

/-! ## The handle -/

/-- The elements of a task queue at the layer `ℓ`: the tasks `(f, a)` below `ℓ` that discharge
`B`. -/
abbrev taskElem {S : Sig} (ℓ : Layer) (v : Val) (B : OblIds) : S.Code :=
  code(∃ f a : Val, ⌜v = hl_val((&f, &a))⌝ ∗ taskCode ℓ f a B)

/-- The guarantee of a task queue: the queue's. -/
abbrev taskQueueTrSpec (ql : Val) : TrProp (EventCfg Exp State Empty) :=
  queueTrSpec ql

section Handle
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The task queue `ql` at the layer `ℓ`: the queue whose elements are tasks below `ℓ`. -/
abbrev isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) : S.iProp :=
  isQueue ql γ ℓ (taskElem ℓ)

/-- The guarantee of the handle. -/
theorem guar_isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) :
    ⊢ isTaskQueue (S := S) ql γ ℓ ⊨ₜ[2] taskQueueTrSpec ql :=
  GuarOfAt.guar_of

end Handle

/-! ## The specifications -/

section Specs
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- Putting the task `f a` at the knowledge `G`: its obligations `B`, children of `p`, move into
the queue, each paying one unit of fuel at the layer `ℓ.succ.succ`; the steps are paid by the
bill `D` of the thread with the fuel `μ` of each of its obligations. -/
theorem putTask_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds) (ql f a : Val)
    (γ : QueueName) (ℓ : Layer) (p : Parent) (K B : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 1 μ) ∗ thKids i D ∗ Par.kids p K ∗ ⌜B ⊆ K⌝ ∗
        ([∗set] b ∈ B, Obl.fuel b ℓ.succ.succ 1) ∗ isTask G ℓ f a B ∗ isTaskQueue ql γ ℓ }}
      hl(v(&putTask) v(&ql) v(&f) v(&a)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ thKids i D ∗ Par.kids p (K \ B) }} := by
  obtain ⟨μe, henq⟩ := Queue.enqueue_spec (S := S)
  refine ⟨10 + μe, fun G i D ql f a γ ℓ p K B => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HKi, HK, %hBK, HFB, Htask, #IQ⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fe⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold putTask
  lwp_pures
  lwp_apply henq G i D ql hl_val((&f, &a)) γ ℓ (taskElem ℓ) p K B $$
      [$HD $Fe $HKi $HK $HFB $IQ Htask] with ⟨HT, HD, HKi, HK⟩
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
holds, with one unit of fuel at the layer `ℓ` for each obligation of the thread's bill, lifted to
the task's layer; then its container is discharged. The worker (`b = true`) renews its inbox. -/
theorem runTask_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds) (ql : Val)
    (γ : QueueName) (ℓ : Layer) (m : Measure) (b : Bool) (wg : OblId),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 1 μ) ∗ ([∗set] g ∈ D, Obl.fuel g ℓ 1) ∗
        thKids i D ∗ (if b then Queue.worker γ wg else emp) ∗ isTaskQueue ql γ ℓ }}
      hl(v(&runTask) v(&ql)) @ G ; i ; ⊤
    l{{ (v : Val), RET v; if b then iprop(∃ ng : OblId, thKids i (D.insert ng) ∗
          thCarriers i (D.insert ng) ∗ ⌜ng ∉ D⌝ ∗ Queue.worker γ ng ∗ oblKids wg ∅ ∗
          Obl.assigned wg 1 ∗ Obl.fuel ng ℓ m)
        else iprop(thKids i D ∗ thCarriers i D) }} := by
  obtain ⟨μd, hdeq⟩ := Queue.dequeue_spec (S := S)
  refine ⟨10 + μd, fun G i D ql γ ℓ m b wg => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, Ft, HKi, HW, #IQ⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fd⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold runTask
  lwp_pures
  lwp_apply hdeq G i D ql γ ℓ (taskElem ℓ) (m + ((9 : Nat) : Measure) + 1) b wg $$
    [$HD $Fd $HKi $HW $IQ] with %x ⟨HT, Hx⟩
  ihave %hx := Queue.dequeueRes_cases _ _ _ _ _ _ _ _ x $$ Hx
  rcases hx with rfl | ⟨v, rfl⟩
  · cases b with
    | false =>
      simp only [dequeueRes, Bool.false_eq_true, ↓reduceIte]
      icases Hx with ⟨HKi, HD⟩
      lwp_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT HKi HD
    | true =>
      simp only [dequeueRes, ↓reduceIte]
      icases Hx with ⟨%ng, HKi, HD, %hng, HW, Kwg, Awg, Fng⟩
      icases (Obl.fuel_add ng ℓ _ 1).1 $$ Fng with ⟨Fng, -⟩
      icases (Obl.fuel_add ng ℓ m _).1 $$ Fng with ⟨Fng, Fng9⟩
      ihave HF := Obl.fuels_insert D ng ℓ _ $$ Fng9 HF
      lwp_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT
      iexists ng
      iframe HKi HD HW Kwg Awg Fng
      ipureintro
      exact hng
  · simp only [dequeueRes]
    icases Hx with ⟨%g, %B, ⟨%f, %a, %hv, Htask⟩, Kg, Ag, Fg, %hg, Hb⟩
    subst hv
    unfold isTask
    icases Htask with ⟨%ℓt, %hlt, %μt, Hrun⟩
    icases (Obl.fuel_add g ℓ _ 1).1 $$ Fg with ⟨Fg, Fg1⟩
    icases (Obl.fuel_add g ℓ m _).1 $$ Fg with ⟨-, Fg9⟩
    ihave HF := Obl.fuels_insert D g ℓ _ $$ Fg9 HF
    ihave Ft := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g ℓ 1) hg).2 $$ [Fg1 Ft]
    · iframe Fg1 Ft
    have hgg : g ∈ D.insert g := OblIds.mem_insert.2 (.inl rfl)
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hb with ⟨HKi, HD⟩
      lwp_pures
      imod Obl.fuel_extend_set (D.insert g) hlt μt $$ Ft with Ft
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
      have hng' : ng ∉ D.insert g := by
        simp only [OblIds.mem_insert]
        grind
      icases (Obl.fuel_add ng ℓ _ 1).1 $$ Fng with ⟨Fng, Fng1⟩
      icases (Obl.fuel_add ng ℓ m _).1 $$ Fng with ⟨Fng, Fng9⟩
      ihave HF := Obl.fuels_insert (D.insert g) ng ℓ _ $$ Fng9 HF
      ihave Ft := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g ℓ 1) hng').2 $$ [Fng1 Ft]
      · iframe Fng1 Ft
      lwp_pures
      imod Obl.fuel_extend_set ((D.insert g).insert ng) hlt μt $$ Ft with Ft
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
(`b = true`), at the queue's layer `ℓ ≥ 1`, each pass is paid by the fuel of the inbox and renews
it; without (`D = ∅`), the passes cost nothing. By coinduction. -/
theorem worker_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds) (ql : Val)
    (γ : QueueName) (ℓ : Layer) (b : Bool),
    l{{ thCarriers i D ∗ thKids i D ∗
        (if b then iprop(∃ g : OblId, ⌜D = {g} ∧ 1 ≤ ℓ⌝ ∗ Obl.fuel g ℓ μ ∗ Queue.worker γ g)
          else iprop(⌜D = ∅⌝)) ∗ isTaskQueue ql γ ℓ }}
      hl(v(&worker) v(&ql)) @ G ; i ; ⊤
    l{{ (v : Val), RET v; False }} := by
  obtain ⟨μr, hrun⟩ := runTask_spec (S := S)
  refine ⟨((5 : Nat) : Measure) + (μr + 1), fun G i D ql γ ℓ b => ?_⟩
  lwp_start
  iintro ⟨HD, HKi, HW, #IQ⟩ HΦ
  cases b with
  | true =>
    simp only [↓reduceIte]
    icases HW with ⟨%g, %⟨hD, hℓ⟩, Fg, Wk⟩
    subst hD
    lwp_cofix as IH generalizing %g
    icases (Obl.fuel_add g ℓ _ _).1 $$ Fg with ⟨Fs, Fr⟩
    ihave HF := Obl.fuels_singleton g ℓ _ $$ Fs
    icases (Obl.fuel_add g ℓ μr 1).1 $$ Fr with ⟨Fr, F1⟩
    imod Obl.fuel_layer_mono (ℓ₁ := 1) g μr hℓ $$ Fr with Fr
    unfold worker
    lwp_rec
    lwp_apply hrun G i {g} ql γ ℓ (((2 : Nat) : Measure) + (((5 : Nat) : Measure) + (μr + 1)))
      true g $$ [$HD $HKi $IQ Wk Fr F1] with %v Hv
    · isplitl [Fr]
      · iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 1 μr)).2 $$ Fr
      isplitl [F1]
      · iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g ℓ 1)).2 $$ F1
      iexact Wk
    icases Hv with ⟨HT, %ng, HKi, HD, %hng, Wk, Kg, Ag, Fng⟩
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
    icases (Obl.fuel_add ng ℓ _ _).1 $$ Fng with ⟨F2, Fng⟩
    ihave HF := Obl.fuels_singleton ng ℓ _ $$ F2
    lwp_pure
    lwp_pure
    iapply IH $$ %ng HT HD HKi HΦ Fng Wk
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases HW with %hD
    subst hD
    lwp_cofix as IH
    ihave ∗HF := Obl.fuels_empty ((1 : Nat) : Measure)
    unfold worker
    lwp_rec
    lwp_apply hrun G i ∅ ql γ ℓ 0 false 0 $$ [$HD $HKi $IQ] with %v ⟨HT, HKi, HD⟩
    · isplitl []
      · iapply BigSepS.bigSepS_empty.2
      isplitl []
      · iapply BigSepS.bigSepS_empty.2
      iempintro
    ihave ∗HF := Obl.fuels_empty ((2 : Nat) : Measure)
    lwp_pure
    lwp_pure
    iapply IH $$ HT HD HKi HΦ

/-- Making a task queue at the layer `ℓ ≥ 1` at the knowledge `G`: the queue, whose invariant is
installed with the worker's inbox at the layer `ℓ`, made a child of the thread for the time of the
fork, which moves it to the worker. The steps are paid by the bill `D` of the thread with the fuel
`μ` of each of its obligations. -/
theorem init_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds) (ℓ : Layer),
    1 ≤ ℓ →
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ thKids i D }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (ql : Val) (γ : QueueName), RET ql; thCarriers i D ∗ thKids i D ∗
        isTaskQueue ql γ ℓ }} := by
  obtain ⟨μi, hinit⟩ := Queue.init_spec (S := S)
  obtain ⟨μw, hw⟩ := worker_spec (S := S)
  refine ⟨10 + μi, fun G i D ℓ hℓ => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HKi⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ Fs with ⟨HF, Fi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold init
  lwp_pures
  lwp_apply hinit G i D $$ [$HD $Fi] with %ql %γ ⟨HT, HD, Hmk⟩
  imod Hmk $$ %⊤ %(taskElem ℓ) [] with Hq
  · ipureintro
    solve_ndisj
  imod Obl.new ⊤ (.thread i) D D ℓ (((3 : Nat) : Measure) + (1 + μw)) $$ [] HKi HD with
    ⟨%gj, %hgj, HKi, HD, Kgj, Agj, Fgj, #Wgj⟩
  · iapply Par.le_thread
  imod Queue.isQueue_initialize ql γ ℓ (taskElem ℓ) gj $$ Hq Kgj Wgj Agj with ⟨#IQ, Wk⟩
  icases (Obl.fuel_add gj _ _ _).1 $$ Fgj with ⟨F3, Fgj⟩
  icases (Obl.fuel_add gj _ _ _).1 $$ Fgj with ⟨Fmv, Fw⟩
  icases Obl.fuels_add_nat _ (m₁ := 3) (m₂ := 6) rfl $$ HF with ⟨HF3, HF⟩
  ihave HF3 := Obl.fuels_insert _ gj ℓ _ $$ F3 HF3
  ihave Fmv := Obl.fuels_singleton gj ℓ 1 $$ Fmv
  lwp_pures
  lwp_fork {gj} $$ [Fw Wk]
  · iintro %j HTj HAj HKj HDj
    lwp_apply hw G j {gj} ql γ ℓ true $$ [$HDj $HKj $IQ Fw Wk] with %v ⟨-, Hf⟩
    · iexists gj
      iframe Fw Wk
      ipureintro
      exact ⟨rfl, hℓ⟩
    iexfalso
    iexact Hf
  case hK =>
    intro z hz
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  have hfork : ∀ z, z ∈ D.insert gj \ {gj} ↔ z ∈ D := fun z => by
    rw [Iris.Std.LawfulSet.mem_diff, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton]
    exact ⟨fun ⟨h₁, h₂⟩ => h₁.resolve_left h₂, fun h => ⟨.inr h, fun e => hgj (e ▸ h)⟩⟩
  ihave HD := Th.carriers_congr hfork $$ HD
  ihave HKi := Par.kids_congr hfork $$ HKi
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HKi IQ

end Specs

end Lantana.HeapLang.TaskQueue

end
