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

/-! ## The main thread -/

section Spec
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)} (F : FlagSpec S flagTr tokenTr)

/-- The level of the commitment to make a flag and a task queue: that of the guarantees of the
flag's handle and of the queue's. -/
abbrev flagAndQueueLevel : Ordinal.{0} := max 2 (Rank.succ F.level)

/-- What the main thread commits to: a flag and a task queue exist. -/
abbrev flagAndQueue : S.Code :=
  code((∃ (x : Loc) (k : OblId) (ℓ : Layer), F.isFlag x k ℓ) ∗
    (∃ (ql : Val) (γ : QueueName) (ℓ : Layer), isTaskQueue ql γ ℓ))

/-- On a thread with no fair choice, `main` returns `1` and keeps the commitment `kc` to make a
flag and a task queue. Its steps are paid by the bill `{kr, kc}` of the thread, whose children
they are, with the fuel `μ` of each above the flag's layer; `kr` stays a child of the thread. The
flag's obligation `k` is a child of a new obligation `g0` of the thread, and its fuel `ℵ`, made
before `n` is chosen, is lowered to `n` for the task. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    (∀ f : S.Idx, (FairChoices.choice f).thread ≠ i) →
    l{{ thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g ℓf.succ μ) ∗
        thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗
        finallyI (flagAndQueueLevel F) flagN kc 1 (flagAndQueue F) }}
      hl(v(&main) #()) @ S.known ; i ; ⊤
    l{{ RET v1; thCarriers i {kr} ∗ thKids i {kr} }} := by
  obtain ⟨μti, hti⟩ := TaskQueue.init_spec (S := S)
  obtain ⟨μfi, hfi⟩ := F.init_spec
  obtain ⟨μd, hd⟩ := decrReentrant_spec F
  obtain ⟨μfw, hfw⟩ := F.wait_spec
  refine ⟨20 + μti + μfi + μd + μfw, fun i kr kc hi => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hne, Hkc, Hfc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfw⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hd⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfi⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hti⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold main
  lwp_pures
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μti (Ordinal.zero_le _) $$ Hti with Hti
  lwp_apply hti S.known i {kr, kc} ℓq (Ordinal.ofNat_le_ofNat_iff.mpr (by decide)) $$
    [$HD $Hti $HK] with %ql %γ ⟨HT, HD, HK, #IQ⟩
  lwp_pures
  imod Obl.new ⊤ (.thread i) {kr, kc} {kr, kc} ℓf (((7 : Nat) : Measure) + (μfi + μd)) $$ [] HK HD
    with ⟨%g0, %hg0, HK, HD, Kg0, Ag0, Fg0, #Wg0⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add g0 _ _ _).1 $$ Fg0 with ⟨F0, Fg0⟩
  icases (Obl.fuel_add g0 _ _ _).1 $$ Fg0 with ⟨F0fi, F0d⟩
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μfi (Ordinal.zero_le _) $$ Hfi with Hfi
  imod Obl.fuel_layer_mono g0 (ℓ₁ := 0) μfi (Ordinal.zero_le _) $$ F0fi with F0fi
  ihave Hfi := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 μfi) hg0).2 $$ [$F0fi $Hfi]
  ihave Hle := Par.le_obl (ℓq := ℓf) g0 (Ordinal.le_refl _) $$ Wg0
  lwp_apply hfi i (({kr, kc} : OblIds).insert g0) ℓf ℵ (.obl g0) ∅ ∅ $$ [$HD $Hfi $Hle $Kg0] with
    %x %k ⟨HT, HD, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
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
    constructor
    · rintro ⟨hz, h | h | h⟩
      · exact .inl h
      · exact .inr h
      · exact absurd h hz
    · rintro (h | h)
      · exact ⟨fun h' => hg0 (.inr (h.symm.trans h')), .inl h⟩
      · exact ⟨fun h' => hne (h.symm.trans h'), .inr (.inl h)⟩
  have hkr : ({kr} : OblIds) ⊆ {kr, kc} := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  have hg0r : g0 ∉ ({kr} : OblIds) := fun h => hg0 (hkr _ h)
  ihave HD := Th.carriers_congr hkc $$ HD
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HF := Obl.fuels_subset _ hkr $$ HF
  icases Obl.fuels_add_nat _ (m₁ := 7) (m₂ := 10) rfl $$ HF with ⟨HF7, HF⟩
  ihave HF7 := Obl.fuels_insert _ g0 ℓf _ $$ F0 HF7
  lwp_pures
  icases Obl.fuels_add_nat _ (m₁ := 1) (m₂ := 4) rfl $$ HF7 with ⟨HF1, HF7⟩
  ihave Hpre := stepPre_nil i _ $$ HD HF1
  lwp_apply glwp_chooseNat hi $$ [$Hpre] with %n ⟨HT, HD, -⟩
  lwp_pures
  ihave Hd := BigSepS.bigSepS_subseteq hkr $$ Hd
  imod Obl.fuel_layer_mono_set {kr} (ℓ₁ := 1) (ℓ₂ := ℓf.succ) μd
    ((Ordinal.ofNat_le_ofNat_iff (m := 1) (n := 5)).mpr (by decide)) $$ Hd with Hd
  imod Obl.fuel_layer_mono g0 (ℓ₁ := 1) (ℓ₂ := ℓf) μd
    ((Ordinal.ofNat_le_ofNat_iff (m := 1) (n := 4)).mpr (by decide)) $$ F0d with F0d
  ihave Hd := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 1 μd) hg0r).2 $$ [$F0d $Hd]
  imod Obl.fuel_mono k ℓf (μ₁ := ((n : Int).toNat : Measure))
    (Ordinal.le_of_lt (Measure.rep_embed_lt_rep_large _ _ _)) $$ Fk with Fk
  ihave Hrun := hd ql γ x k n $$ [Fk Htk Hkk]
  · unfold decrRes
    iframe Fk Htk Hkk Hflag IQ
  lwp_apply Task.knownRuns_run S.known 1 μd decrReentrant (vArg ql x n) {k} i
    (({kr} : OblIds).insert g0) (.obl g0) ((∅ : OblIds).insert k) $$ [$Hrun $HK $HD $Hd $Kg0]
    with %v ⟨HT, HK, HD, Kg0⟩
  · ipureintro
    intro z hz
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 (OblIds.mem_insert.2 (.inl rfl)) $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HD D0 with HD
  have hg0e : ∀ z, z ∈ (({kr} : OblIds).insert g0).erase g0 ↔ z ∈ ({kr} : OblIds) := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton] at hg0r ⊢
    constructor
    · rintro ⟨hz, h | h⟩
      · exact absurd h hz
      · exact h
    · intro h
      exact ⟨fun h' => hg0r (h'.symm.trans h), .inr h⟩
  ihave HD := Th.carriers_congr hg0e $$ HD
  ihave HK := Par.kids_congr hg0e $$ HK
  lwp_pures
  ihave Hfw := BigSepS.bigSepS_subseteq hkr $$ Hfw
  lwp_apply hfw i {kr} x k ℓf $$ [$HD $Hfw $Hflag] with ⟨HT, HD, -⟩
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK

/-- The commitments of the main thread `i`, `kr` to return `1` and `kc` to make a flag and a task
queue, as finallys, with its bill, their fuel `μ` and its children. -/
def mainRes (i : ThreadId) (μ : Measure) : S.iProp :=
  iprop(∃ kr kc : OblId, finallyI 0 returnN kr 1 (exits v1 @ i) ∗
    finallyI (flagAndQueueLevel F) flagN kc 1 (flagAndQueue F) ∗
    (thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g ℓf.succ μ) ∗
      thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅))

end Spec

/-! ## The runs and the guarantee -/

/-- The main thread `i` returns `1`, and a flag is made that is always `0` until `1`, or `1`; in
particular, the chain of tasks run by the worker sets it. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ ◇ₜ (∃ₜ x : Loc, isFlagTr x)

/-- Moreover, a task queue is made whose lock makes release progress: whenever its lock is held,
it is eventually released. -/
def rQueue : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ (∃ₜ (next : Loc) (curr : Loc), releaseProgress next curr)

/-- What the commitments guarantee over a flag: eventually the main thread has returned `1`, and
eventually a flag and a task queue exist, from the guarantees of the flag and of the queue; the
obligations and the resources do not show. -/
def gMain (flagTr : Loc → TrProp (EventCfg Exp State Empty)) (i : ThreadId) :
    TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ
    ◇ₜ ((∃ₜ x : Loc, flagTr x) ∧ₜ (∃ₜ ql : Val, taskQueueTrSpec ql)) ∧ₜ ⌜True⌝ₜ

theorem gMain_external_subset (i : ThreadId) :
    gMain Flag.flagTrSpec i ⊆ (rMain i ∧ₜ rQueue) := by
  intro τ ⟨hr, ⟨m, hm, ⟨⟨x, hx⟩, ⟨ql, hq⟩⟩, hbef⟩, _⟩
  obtain ⟨-, -, next, curr, -, hrp⟩ := Queue.release_progress ql _ hq
  exact ⟨⟨hr, m, hm, ⟨x, Flag.flagTrSpec_external_subset x _ hx⟩, hbef⟩, m, hm,
    ⟨next, curr, hrp⟩, hbef⟩

section Guarantee
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- Checked at the level above the finallys, the guarantees of the flag and of the task queue at
the level of the content of their finally. -/
theorem guar_mainRes (F : FlagSpec S flagTr tokenTr) (i : ThreadId) (μ : Measure) :
    ⊢ mainRes F i μ ⊨ₜ[Rank.succ (flagAndQueueLevel F)] gMain flagTr i := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## The premise of the adequacy theorems -/

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #())]

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

section Main
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- The premise of the main thread at the initial state, over any flag, when the main thread has
no fair choice: the commitments are allocated as finallys, their resource guarantees `gMain`, and
from it the main thread runs `main`, keeps both commitments and terminates with `1`. -/
theorem main_pre (F : FlagSpec S flagTr tokenTr)
    (hi : ∀ f : S.Idx, (FairChoices.choice f).thread ≠ 0) :
    threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] gMain flagTr 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v1⌝) }}) := by
  obtain ⟨μ, hmain⟩ := main_spec F
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ ℓf.succ μ $$ [] HK HD with
    ⟨%kc, -, HK, HD, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %(flagAndQueueLevel F) %flagN %(flagAndQueue F) with Hfc
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ ℓf.succ μ $$ [] HK HD with
    ⟨%kr, %hkr, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits v1 @ 0) with Hfr
  have hne : kr ≠ kc := fun h => hkr (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists Rank.succ (flagAndQueueLevel F), mainRes F 0 μ
  isplitr
  · iapply guar_mainRes
  unfold mainRes
  isplitl [Hfr Hfc HD Fkc Fkr HK Hkr Hkc]
  · iexists kr, kc
    iframe Hfr Hfc HD HK Hkr Hkc
    isplitl
    · iapply (OblIds.bigSepS_insert hkr).2
      iframe Fkr
      iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g ℓf.succ μ)).2 $$ Fkc
    ipureintro
    exact hne
  iintro ⟨%kr, %kc, Hfr, Hfc, HD, HF, HK, %hne, Hkr, Hkc⟩
  imodintro
  iapply Sig.glwp_mupd
  iapply hmain 0 kr kc hi [] $$ [$HT $HD $HF $HK $Hkc $Hfc]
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

/-- The signature of the client: the resources of the queue and of its lock, over data in `Type`,
go in `ExtRes`, those over layers in `ExtRes₁`; the flag needs none. -/
abbrev clientSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int (Option OblId) IntMap) × GenMap (GhostVarR Int) ×
      GenMap (GhostVarR Unit) × GenMap (GhostVarR (List (Val × OblIds))) ×
      GenMap (GhostVarR OblId))
    (ExtRes₁ := GenMap (GhostMapR Int TicketInfo IntMap) × GenMap LockLevelR)

/-- Over any flag at the client's signature, in every fair behavior from the initial
configuration, the commitments' guarantee holds. -/
theorem gMain_of_isBehavior {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : FlagSpec clientSig flagTr tokenTr) (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    gMain flagTr 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := clientSig) (main_pre F nofun)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag is
made that is always `0` until `1`, or `1`, and a task queue is made whose lock makes release
progress. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ :=
  gMain_external_subset 0 τ (gMain_of_isBehavior Flag.spec τ hbeh hfair hpos hinit)

/-- Safety: in every fair behavior from the initial configuration, no thread is ever stuck, and
once the main thread has returned, its value is `1`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v1)
    (main_pre Flag.spec nofun) ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- Liveness and safety together, on the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨adequacy τ hbeh hfair hpos hinit, safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.TaskQueueClient

end
