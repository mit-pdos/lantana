/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueClient
public import Lantana.Budget.HeapLang.Lib.FlagSpec
public import Lantana.Budget.HeapLang.Lib.TaskQueue

/-! # A client of the task queue: a reentrant task, paid by units

The example `Lantana.HeapLang.Examples.TaskQueueClient` with a unit of a depth in place of fuel
of a measure, over any flag `F` that meets the specifications paid by units
(`FlagSpec.Budgeted F`). The task `decrReentrant` has the depth `decrDepth`, above those of
`Flag.set` and `putTask`, and its runs at every argument are paid by units of it at the layer `1`;
they are known together by coinduction (`decrReentrant_spec`), from the resources of the
argument (`decrRes`), among them `n` units of fuel of the flag's obligation `k` at its layer `ℓf`,
each the seed with which one `putTask` moves `k` into the queue. That fuel is a unit of the
depth `0` before `n` is chosen, which pays `n` steps once `n` is known.

`main` has the depth `mainDepth`, above those of the functions it calls, and is paid by a unit of
it for each of its two obligations `kr` and `kc`, in fuel of a layer `L` above the flag's `ℓf`.
The flag's obligation is a child of a new obligation `g0` of the thread, with its own gas of the
depth of the body of `main` (`Budget.new_gas`). The commitments are made at `mainLayer`, each with
a seed, which funds `main` at the layer `ℓf.succ` (`mainRes`, `main_pre`). The programs, the
resources of the task, the properties of the runs and their guarantee, the initial configuration,
the signature and the statements of the closed theorems are the example's; the client over the
stable flag (`Lantana.HeapLang.Examples.TaskQueueFlagStableClient.Budgeted`) reuses the guarantee
on the runs, `gMain_of_isBehavior`.

## Main statements
`decrDepth`, `mainDepth`, `decrReentrant_spec`, `main_spec`, `mainLayer`, `mainRes`,
`guar_mainRes`, `main_pre`, `gMain_of_isBehavior`, `adequacy`, `safety_adequacy`,
`liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TaskQueueClient.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (v1)
open Lantana.HeapLang.Flag.Budgeted (setDepth waitDepth)
open Lantana.HeapLang.Queue (QueueName)
open Lantana.HeapLang.TaskQueue (isTaskQueue)
open Lantana.HeapLang.TaskQueue.Budgeted (putTaskDepth)
open Lantana.HeapLang.TicketLock (TicketInfo IntMap)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The depth of the task `decrReentrant`, which calls `Flag.set` or `putTask`. -/
abbrev decrDepth : Depth := Depth.above [setDepth, putTaskDepth]

/-- The depth of `main`, which calls `TaskQueue.init`, `Flag.init`, the task and `Flag.wait`. -/
abbrev mainDepth : Depth :=
  Depth.above [TaskQueue.Budgeted.initDepth, Flag.Budgeted.initDepth, decrDepth, waitDepth]

/-! ## The task -/

section Spec
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)} (F : FlagSpec S flagTr tokenTr)

/-- The runs of the task at every argument, at the layer `1` below the queue's, paid by units of
`decrDepth`, known together by coinduction from the resources of their arguments: after the
β-step and the pure steps, at `n ≤ 0` the task sets the flag, discharging `k`; at `n > 0` it puts
itself at `n - 1`, moving `k` into the queue with one of its `n` units of fuel as the seed, with
the runs at `n - 1` that the hypothesis of the coinduction gives from the rest. -/
theorem decrReentrant_spec (FB : FlagSpec.Budgeted F) (ql : Val) (γ : QueueName) (x : Loc)
    (k : OblId) (n : Int) :
    decrRes F ql γ x k n ⊢
      Task.Budgeted.knownRuns S.known 1 decrDepth decrReentrant (vArg ql x n) {k} := by
  refine Task.Budgeted.knownRuns_cofix (R := fun n => decrRes F ql γ x k n)
    (f := fun _ => decrReentrant) (a := fun n => vArg ql x n) (K := fun _ => {k})
    (.gas (Depth.inner [setDepth, putTaskDepth])) (Budget.Cost.gas_below (by depth_lt))
    (fun G _ hself n i D p K' => ?_)
    (fun _ => by unfold decrReentrant; exact purePrimStep_of_pureExecCtx trivial) n
  lwp_start
  iintro ⟨⟨Fk, Htk, Kk, #Hflag, #IQ⟩, HKi, HD, HB, HP, %hK⟩ HΦ
  ihave HGas := (Budget.paid_gas _).1 $$ HB
  lwp_expr_simp
  gas_pures
  by_cases hn : n ≤ 0
  · rw [decide_eq_true hn]
    gas_pures
    gas_unit HB : setDepth
    lwp_apply FB.set_spec 1 i D x k ℓf p K' $$ [$HD $HB $HP $Kk $Htk $Hflag] with
      ⟨HT, HD, HP, -⟩
    · ipureintro
      exact hK _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
    iapply HΦ
    iframe HT HKi HD
    rw [← OblIds.erase_eq_diff]
    iexact HP
  rw [decide_eq_false hn]
  gas_pures
  have hn' : n.toNat = 1 + (n - 1).toNat := by omega
  icases (Obl.fuel_add_nat k ℓf hn').1 $$ Fk with ⟨Fk1, Fk⟩
  ihave Hrun := hself (n - 1) $$ [Fk Htk Kk]
  · dsimp only [decrRes]
    iframe Fk Htk Kk Hflag IQ
  ihave Htask := Task.isTask_intro (ℓ := ℓq) (Ordinal.ofNat_lt_ofNat_iff.mpr (by decide)) $$ Hrun
  ihave Fk1 := (Budget.seed_singleton k ℓf).2 $$ Fk1
  rw [← decrReentrant.eq_def]
  gas_unit HB : putTaskDepth
  lwp_apply TaskQueue.Budgeted.putTask_spec 1 Ordinal.zero_lt_one G i D ql decrReentrant
      (vArg ql x (n - 1)) γ ℓq p K' {k} $$ [$HD $HB $HKi $HP $Fk1 $Htask $IQ] with
    ⟨HT, HD, HKi, HP⟩
  · ipureintro
    exact hK
  iapply HΦ
  iframe HT HKi HD HP

/-! ## The main thread -/

/-- On a thread with no fair choice, `main` returns `1` and keeps the commitment `kc` to make a
flag and a task queue. It is paid by a unit of `mainDepth` for each obligation of the bill
`{kr, kc}` of the thread, whose children they are, in fuel of a layer `L` above the flag's `ℓf`;
`kr` stays a child of the thread. The flag's obligation `k` is a child of a new obligation `g0` of
the thread, and its unit pays the `n` steps of the task once `n` is chosen. -/
theorem main_spec (FB : FlagSpec.Budgeted F) (L : Layer) (h : ℓf < L) (i : ThreadId)
    (kr kc : OblId) (hi : ∀ f : S.Idx, (FairChoices.choice f).thread ≠ i) :
    l{{ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} L mainDepth ∗ thKids i {kr, kc} ∗
        ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI (flagAndQueueLevel F) flagN kc 1 (flagAndQueue F) }}
      hl(v(&main) #()) @ S.known ; i ; ⊤
    l{{ RET v1; thCarriers i {kr} ∗ thKids i {kr} }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hne, Hkc, Hfc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_pures
  gas_unit HB : TaskQueue.Budgeted.initDepth
  lwp_apply TaskQueue.Budgeted.init_spec L S.known i {kr, kc} ℓq (by layer_le) $$
    [$HD $HB $HK] with %ql %γ ⟨HT, HD, HK, #IQ⟩
  gas_pures
  imod Budget.new_gas ⊤ (.thread i) {kr, kc} {kr, kc} ℓf
    (Depth.inner [TaskQueue.Budgeted.initDepth, Flag.Budgeted.initDepth, decrDepth, waitDepth]) $$
    [] HK HD with ⟨%g0, %hg0, HK, HD, Kg0, Ag0, -, HG0, #Wg0⟩
  · iapply Par.le_thread
  ihave Hle := Par.le_obl (ℓq := ℓf) g0 (Ordinal.le_refl _) $$ Wg0
  gas_unit HB : Flag.Budgeted.initDepth at 0
  lwp_apply FB.init_spec 0 i (({kr, kc} : OblIds).insert g0) ℓf 0 (.obl g0) ∅ ∅ $$
    [$HD $HB $Hle $Kg0] with %x %k ⟨HT, HD, -, Kg0, -, Hkk, HUk, Htk, #Hflag⟩
  imod Level.finallyI_discharge_mupd (E := ⊤) (.thread i) (({kr, kc} : OblIds).insert g0)
    (by simp) $$ HK Hkc Hfc [] with ⟨-, HK, #Hdc⟩
  · isplitl
    · iexists x, k, ℓf
      iexact Hflag
    iexists ql, γ, ℓq
    iexact IQ
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HD Hdc with HD
  have hkc : ∀ z, z ∈ (({kr, kc} : OblIds).insert g0).erase kc ↔
      z ∈ ({kr} : OblIds).insert g0 := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_insert, OblIds.mem_pair,
      Iris.Std.LawfulSet.mem_singleton] at hg0 ⊢
    grind
  have hkr : ({kr} : OblIds) ⊆ {kr, kc} := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  have hg0r : g0 ∉ ({kr} : OblIds) := fun h => hg0 (hkr _ h)
  ihave HD := Th.carriers_congr hkc $$ HD
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HGas := Budget.gas_subset _ _ hkr $$ HGas
  gas_pures
  gas_fuel HF1
  ihave Hpre := stepPre_nil i _ $$ HD HF1
  lwp_apply glwp_chooseNat hi $$ [$Hpre] with %n ⟨HT, HD, -⟩
  gas_pures
  imod Budget.pay (.steps (n : Int).toNat) trivial $$ HUk with Fk
  ihave Fk := (Budget.paid_singleton k _).1 $$ Fk
  ieval (dsimp only [Budget.Cost.measure]) at Fk
  ihave Hrun := decrReentrant_spec F FB ql γ x k n $$ [Fk Htk Hkk]
  · unfold decrRes
    iframe Fk Htk Hkk Hflag IQ
  ihave Kg0 := Par.kids_congr (K' := ({k} : OblIds)) (fun z => by simp) $$ Kg0
  gas_unit HB : decrDepth at 1
  lwp_apply Task.Budgeted.knownRuns_run S.known 1 decrDepth decrReentrant (vArg ql x n) {k} i
    (({kr} : OblIds).insert g0) (.obl g0) {k} $$ [$Hrun $HK $HD $HB $Kg0] with
    %v ⟨HT, HK, HD, Kg0⟩
  · ipureintro
    exact fun _ h => h
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 (OblIds.mem_insert.2 (.inl rfl)) $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HD D0 with HD
  have hg0e : ∀ z, z ∈ (({kr} : OblIds).insert g0).erase g0 ↔ z ∈ ({kr} : OblIds) := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton] at hg0r ⊢
    grind
  ihave HD := Th.carriers_congr hg0e $$ HD
  ihave HK := Par.kids_congr hg0e $$ HK
  iclear HG0
  gas_pures
  gas_unit HW : waitDepth
  lwp_apply FB.wait_spec L i {kr} x k ℓf h $$ [$HD $HW $Hflag] with ⟨HT, HD, -⟩
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK

/-- The layer of the obligations of the main thread, above the layer `ℓf.succ` of the funds of
`main`. -/
abbrev mainLayer : Layer := ℓf.succ.succ

/-- The commitments of the main thread `i`, `kr` to return `1` and `kc` to make a flag and a task
queue, as finallys, with its bill, the seed of its funds and its children. -/
def mainRes (i : ThreadId) : S.iProp :=
  iprop(∃ kr kc : OblId, finallyI 0 returnN kr 1 (exits v1 @ i) ∗
    finallyI (flagAndQueueLevel F) flagN kc 1 (flagAndQueue F) ∗
    (thCarriers i {kr, kc} ∗ Budget.seed {kr, kc} mainLayer ∗ thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗
      oblKids kr ∅ ∗ oblKids kc ∅))

end Spec

/-! ## The guarantee and the premise of the adequacy theorems -/

section Main
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- Checked at the level above the finallys, the guarantees of the flag and of the task queue at
the level of the content of their finally. -/
theorem guar_mainRes (F : FlagSpec S flagTr tokenTr) (i : ThreadId) :
    ⊢ mainRes F i ⊨ₜ[Rank.succ (flagAndQueueLevel F)] gMain flagTr i := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

/-- The premise of the main thread at the initial state, over any flag that meets the
specifications paid by units, when the main thread has no fair choice: the commitments are
allocated as finallys at `mainLayer`, each with one unit of fuel, the seed of the funds of
`main`; their resource guarantees `gMain`, and from it the main thread runs `main`, keeps both
commitments and terminates with `1`. -/
theorem main_pre (F : FlagSpec S flagTr tokenTr) (FB : FlagSpec.Budgeted F)
    (hi : ∀ f : S.Idx, (FairChoices.choice f).thread ≠ 0) :
    threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] gMain flagTr 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v1⌝) }}) := by
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ mainLayer 1 $$ [] HK HD with
    ⟨%kc, -, HK, HD, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %(flagAndQueueLevel F) %flagN %(flagAndQueue F) with Hfc
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ mainLayer 1 $$ [] HK HD with
    ⟨%kr, %hkr, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits v1 @ 0) with Hfr
  have hne : kr ≠ kc := fun h => hkr (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists Rank.succ (flagAndQueueLevel F), mainRes F 0
  isplitr
  · iapply guar_mainRes
  unfold mainRes
  isplitl [Hfr Hfc HD Fkc Fkr HK Hkr Hkc]
  · iexists kr, kc
    iframe Hfr Hfc HD HK Hkr Hkc
    isplitl
    · iapply (Budget.seed_pair hne _).2
      iframe Fkr Fkc
    ipureintro
    exact hne
  iintro ⟨%kr, %kc, Hfr, Hfc, HD, HF, HK, %hne, Hkr, Hkc⟩
  imod Budget.seed_unit (L := ℓf.succ) (by layer_lt) mainDepth $$ HF with HB
  imodintro
  iapply Sig.glwp_mupd
  iapply main_spec F FB ℓf.succ (by layer_lt) 0 kr kc hi [] $$ [$HT $HD $HB $HK $Hkc $Hfc]
  · ipureintro
    exact hne
  iintro ⟨HT, HD, HK⟩
  imod Sig.terminate_finally 0 ⊤ v1 kr 0 returnN $$ HT HA HK Hkr Hfr with ⟨-, Hdone⟩
  imodintro
  isplitl
  · iexact Hdone
  ipureintro
  rfl

end Main

/-! ## Adequacy -/

/-- Over any flag at the client's signature that meets the specifications paid by units, in every
fair behavior from the initial configuration, the commitments' guarantee holds. -/
theorem gMain_of_isBehavior {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : FlagSpec clientSig flagTr tokenTr) (FB : FlagSpec.Budgeted F)
    (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    gMain flagTr 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := clientSig) (main_pre F FB nofun)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag is
made that is always `0` until `1`, or `1`, and a task queue is made whose lock makes release
progress. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ :=
  gMain_external_subset 0 τ
    (gMain_of_isBehavior Flag.spec Flag.Budgeted.spec τ hbeh hfair hpos hinit)

/-- Safety: in every fair behavior from the initial configuration, no thread is ever stuck, and
once the main thread has returned, its value is `1`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v1)
    (main_pre Flag.spec Flag.Budgeted.spec nofun)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- Liveness and safety together, on the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨adequacy τ hbeh hfair hpos hinit, safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.TaskQueueClient.Budgeted

end
