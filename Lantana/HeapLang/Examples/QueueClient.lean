/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueClient
public import Lantana.HeapLang.Examples.QueueEnvelope

/-! # The reentrant client of the task queue, at a knowledge of its tasks

The client of `Lantana.HeapLang.Examples.TaskQueueClient` (same program, measures, layers and rank
of tasks) over the task family `QueueEnvelope.taskFamily Γ` of a knowledge `Γ`: the task at `n` is
a claim for every run of the worker, held by its resource (`decrClaim`). Its body is a plain `lWP`
at every knowledge that holds `decrClaim`: the task at `n - 1` is submitted, not run. At a
knowledge that holds `decrClaim` and whose claims run, the main thread runs the task from the
handle and creates the queue, and the trace theorems are those of the library client.
See `docs/program-logic.md`, §2.6.

Main statements: `adequacy`, `safety_adequacy`, `liveness_safety`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.QueueClient

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Flag (flagTk isFlag flagTrSpec v1)
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.TaskQueue (taskQueueTrSpec putMeasure)
open Lantana.HeapLang.Examples.TaskQueueClient (decrReentrant main vArg returnN flagN ℓq ℓf
  one_lt_ℓq one_le_ℓf one_le_ℓf_succ taskRank decrRes mainPost rMain rQueue gMain
  gMain_external_subset tp0 σ0)
open Lantana.HeapLang.Examples.QueueEnvelope (QueueKey TaskData RunData runRes retRes taskFamily
  isClaimQueue ClaimsRun runs_of_lwp isTask_taskFamily)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-! ## The task -/

section Task
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The measure of `Flag.set` (`Flag.set_spec`). -/
abbrev setMeasure : Measure := Classical.choose (Flag.set_spec (GF := GF))

variable [TicketLockG GF] [QueueG GF]

/-- The measure of the task. -/
abbrev decrMeasure : Measure :=
  100 + (setMeasure (GF := GF) + putMeasure (taskRank (Flag.spec (GF := GF))))

/-- The task at `n` on the queue `q` with the flag `z` and its obligation `k`. -/
abbrev decrData (q : Val) (z : Loc) (k : OblId) (n : Int) : TaskData :=
  ⟨decrReentrant, vArg q z n, {k}, 1, decrMeasure (GF := GF)⟩

/-- The claim of the task at `n` for the run `x` of the worker: it returns `()`. -/
abbrev decrKey (q : Val) (z : Loc) (k : OblId) (n : Int) (x : RunData) : QueueKey :=
  ⟨q, ℓq, decrData (GF := GF) q z k n, x, (· = hl_val(#()))⟩

/-- The claims of the tasks, held by their resources. -/
def decrClaim (c : QueueKey) : IProp GF :=
  iprop(∃ (z : Loc) (k : OblId) (n : Int), ⌜c = decrKey (GF := GF) c.q z k n c.x⌝ ∗
    decrRes Flag.spec k z n)

/-- Submission of the task at `n` into the family of every knowledge `Γ` that holds the claims of
the tasks, from its resource alone. -/
theorem isTask_decrReentrant (Γ : QueueKey → IProp GF) (hΓ : ∀ c, decrClaim c ⊢ Γ c) (q : Val)
    (z : Loc) (k : OblId) (n : Int) :
    decrRes Flag.spec k z n ⊢
      Task.isTask (taskRank Flag.spec) (taskFamily Γ q ℓq) ℓq decrReentrant (vArg q z n) {k} :=
  isTask_taskFamily (taskRank Flag.spec) Γ q ℓq (decrData (GF := GF) q z k n) (· = hl_val(#()))
    HasRank.fits one_lt_ℓq fun x => by
      refine BIBase.Entails.trans ?_ (hΓ (decrKey (GF := GF) q z k n x))
      unfold decrClaim
      iintro H
      iexists z, k, n
      iframe H
      ipureintro
      rfl

/-- The body of the task, a plain `lWP` at every knowledge `Γ` that holds the claims of the tasks:
with `n ≤ 0` it sets the flag; else it puts the task at `n - 1`, submitted from its resource
(`isTask_decrReentrant`), moving `k` into the queue at the price of one unit of its fuel. -/
theorem decrReentrant_lwp (Γ : QueueKey → IProp GF) (hΓ : ∀ c, decrClaim c ⊢ Γ c) (q : Val)
    (γ : QueueName) (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds) (k : OblId) (z : Loc)
    (n : Int) (C : List ECtxItem) (Φ : Val → IProp GF) :
    isClaimQueue (taskRank Flag.spec) Γ q γ ℓq ∗
        threadExpr i C hl(v(&decrReentrant) v(&(vArg q z n))) ∗ thKids i G ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g 1 (decrMeasure (GF := GF))) ∗ Par.kids p K ∗ ⌜{k} ⊆ K⌝ ∗
        decrRes Flag.spec k z n ∗
        (threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗ Par.kids p (K \ {k}) -∗
          Φ hl_val(#())) ⊢
      lWP hl(v(&decrReentrant) v(&(vArg q z n))) @ i {{ Φ }} := by
  have hs := Classical.choose_spec (Flag.set_spec (GF := GF))
  iintro ⟨#IQ, HT, HKi, HG, HF, HK, %hK, ⟨Fk, Htk, Kk, #Hflag⟩, HΦ⟩
  have hk : k ∈ K := hK k (LawfulSet.mem_singleton.mpr rfl)
  icases (Obl.fuel_add_set G _ 100 (setMeasure + putMeasure (taskRank Flag.spec))).mp $$ HF
    with ⟨HF, Fm⟩
  icases (Obl.fuel_add_set G _ setMeasure (putMeasure (taskRank Flag.spec))).mp $$ Fm with ⟨Fs, Fp⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold decrReentrant
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  by_cases hn : n ≤ 0
  · -- Set the flag.
    simp only [hn, decide_true]
    lwp_step HT HG HF
    lwp_expr_simp
    imod Obl.fuel_layer_mono_set (ℓ₁ := 0) (ℓ₂ := 1) G setMeasure (Ordinals.Ordinal.zero_le _)
      $$ Fs with Fs
    iapply hs i z G p K k ℓf C $$ [HT HG Fs HK Kk Htk]
    · iframe HT HG Fs HK Kk Htk Hflag
      ipureintro
      exact hk
    iintro ⟨HT, HG, HK, -⟩
    iapply HΦ
    iframe HT HKi HG
    rw [← OblIds.erase_eq_diff]
    iexact HK
  · -- Put the task at `n - 1`, submitted from its resource.
    simp only [hn, decide_false]
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_step HT HG HF
    lwp_expr_simp
    have hn' : n.toNat = 1 + (n - 1).toNat := by omega
    icases (Obl.fuel_add_nat k ℓf hn').mp $$ Fk with ⟨Fk1, Fk⟩
    rw [← decrReentrant.eq_def]
    iapply TaskQueue.putTask_spec_putMeasure (taskRank Flag.spec) (taskFamily Γ q ℓq) i G p K {k}
      γ ℓq
      q decrReentrant (vArg q z (n - 1)) C $$ [HT HKi HG Fp HK Fk1 Fk Htk Kk]
    · dsimp only [TaskQueue.putPre]
      iframe HT HKi HG Fp HK IQ
      isplitr
      · ipureintro
        exact hK
      isplitl [Fk1]
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact Fk1
      iapply isTask_decrReentrant Γ hΓ q z k (n - 1)
      dsimp only [decrRes]
      iframe Fk Htk Kk Hflag
    · iintro ⟨HT, HKi, HG, HK⟩
      iapply HΦ
      iframe

/-- The claims of the tasks run as plain `lWP`s, from the handle of their queue and what the
worker gives them, at every knowledge that holds them (`decrReentrant_lwp`). -/
theorem decrClaim_lwp (Γ : QueueKey → IProp GF) (hΓ : ∀ c, decrClaim c ⊢ Γ c) (c : QueueKey)
    (γ : QueueName) (i : ThreadId) :
    decrClaim c ∗ isClaimQueue (taskRank Flag.spec) Γ c.q γ c.ℓ ∗ runRes c i ⊢
      lWP c.expr @ i; ⊤ {{ retRes c i }} := by
  obtain ⟨q, ℓ, d, x, ret⟩ := c
  unfold decrClaim runRes
  iintro ⟨⟨%z, %k, %n, %hc, HD⟩, #IQ, HT, HKi, HG, HF, HK, %hK⟩
  dsimp only at hc
  cases hc
  iapply decrReentrant_lwp Γ hΓ q γ i x.bill x.p x.kids k z n x.ctx
  iframe IQ HT HKi HG HF HK HD
  isplitr
  · ipureintro
    exact hK
  iintro ⟨HT, HKi, HG, HK⟩
  unfold retRes
  iframe
  ipureintro
  rfl

end Task

/-! ## The client at a knowledge

A knowledge `Γ` that holds the claims of the tasks (`hΓ`) and whose claims run (`hrun`). -/

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF] (Γ : QueueKey → IProp GF)

/-- The handle of a queue whose tasks are the plain judgment or the claims held at `Γ`. -/
abbrev isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) : IProp GF :=
  isClaimQueue (taskRank Flag.spec) Γ ql γ ℓ

/-- The persistent part of the task's argument: the flag and the task queue. -/
def isDecrReentrant (arg : Val) (γ : QueueName) (k : OblId) : IProp GF :=
  iprop(∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∧ isFlag x k ℓf ∗
    isTaskQueue Γ ql γ ℓq)

instance isDecrReentrant_persistent (arg : Val) (γ : QueueName) (k : OblId) :
    Persistent (isDecrReentrant Γ arg γ k) := by
  unfold isDecrReentrant; infer_instance

/-- The reentrant task, run directly from the handle of its queue: the claim of its run is held at
`Γ` from its resource (`hΓ`), and runs (`hrun`). -/
theorem decrReentrant_spec (hΓ : ∀ c, decrClaim c ⊢ Γ c)
    (hrun : ClaimsRun (taskRank Flag.spec) Γ) : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds)
    (p : Parent) (k : OblId) (K : OblIds) (γ : QueueName) (arg : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&decrReentrant) v(&arg)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗
          (∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∗
            Obl.fuel k ℓf (n.toNat : Measure) ∗ flagTk x k ∗ isDecrReentrant Γ arg γ k) }}}
        hl(v(&decrReentrant) v(&arg)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} := by
  refine ⟨decrMeasure (GF := GF), fun i G p k K γ arg C => ?_⟩
  iintro %Φ !> ⟨HT, HKi, HG, HF, HK, %hk, Kk, %ql, %x, %n, %harg, Fk, Htk, #DRI⟩ HΦ
  subst harg
  iunfold isDecrReentrant at DRI
  icases DRI with ⟨%ql', %x', %n', %h, #Hflag, #ITQ⟩
  simp only [vArg, Val.pair.injEq, Val.lit.injEq, BaseLit.loc.injEq, BaseLit.int.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  have hc := hΓ (decrKey (GF := GF) ql x k n ⟨G, p, K, C⟩)
  iapply lwp_wand $$ [HT HKi HG HF HK Fk Htk Kk] [HΦ]
  · iapply hrun (decrKey (GF := GF) ql x k n ⟨G, p, K, C⟩) γ i
    isplitl [Fk Htk Kk]
    · iapply hc
      unfold decrClaim
      iexists x, k, n
      isplitr
      · ipureintro
        rfl
      dsimp only [decrRes]
      iframe Fk Htk Kk Hflag
    iframe ITQ
    unfold runRes
    iframe
    ipureintro
    intro z hz
    rw [LawfulSet.mem_singleton] at hz
    subst hz
    exact hk
  · unfold retRes
    iintro %v ⟨%hv, HT, HKi, HG, HK⟩
    subst hv
    iapply HΦ
    iframe

/-- What the main thread commits to: a flag and a task queue exist. -/
abbrev flagAndQueue : IProp GF :=
  iprop((∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
    (∃ (ql : Val) (γ : QueueName) (ℓ : Layer), isTaskQueue Γ ql γ ℓ))

instance flagAndQueue_hasRank :
    HasRank (flagAndQueue Γ)
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero)))) := by
  unfold flagAndQueue
  exact inferInstance

/-- On a thread with no fair choice, `main` returns `1` and keeps its commitment to create a flag
and a task queue. -/
theorem main_spec (hΓ : ∀ c, decrClaim c ⊢ Γ c) (hrun : ClaimsRun (taskRank Flag.spec) Γ) :
    ∃ μ : Measure, ∀ (i : ThreadId) (kl kc : OblId),
    (∀ f : Idx, (FairChoices.choice f).thread ≠ i) →
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kl, kc} ∗
          thCarriers i {kl, kc} ∗ ([∗set] g ∈ ({kl, kc} : OblIds), Obl.fuel g ℓf.succ μ) ∗
          ⌜kl ≠ kc⌝ ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kl 1 (exits v1 @ i) ∗
          finallyI flagN kc 1 (flagAndQueue Γ) }}}
        hl(v(&main) #()) @ i
      l{{{ (v : Val), RET v; threadExpr i [] hl(&v) ∗
        lwp.liftTerm i (fun _ v => iprop(⌜v = v1⌝)) v }}} := by
  obtain ⟨μti, hti⟩ := TaskQueue.init_spec (GF := GF) (taskRank Flag.spec)
  obtain ⟨μfi, hfi⟩ := Flag.init_spec (GF := GF)
  obtain ⟨μd, hd⟩ := decrReentrant_spec Γ hΓ hrun
  obtain ⟨μfw, hfw⟩ := Flag.wait_spec (GF := GF)
  refine ⟨100 + μti + μfi + μd + μfw, fun i kl kc hi => ?_⟩
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hkl, Hkc, HFl, HFc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Ffw⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Fd⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Ffi⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Fti⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold main
  lwp_step HT HG HF
  lwp_expr_simp
  -- The task queue, at layer `ℓq`.
  lwp_bind hl(v(&TaskQueue.init) #()) HT
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μti (Ordinals.Ordinal.zero_le _) $$ Fti with Fti
  iapply hti (fun ql => taskFamily Γ ql ℓq) i {kl, kc} ℓq _
    (fun ql γ => runs_of_lwp (taskRank Flag.spec) Γ hrun ql γ ℓq) $$ [HT HK HG Fti]
  · iframe
    ipureintro
    exact Ordinals.Ordinal.le_of_lt one_lt_ℓq
  iintro %ql %γ ⟨HT, HK, HG, #ITQ⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- A container for the flag's obligation, at the flag's layer.
  imod Obl.new ⊤ (.thread i) {kl, kc} {kl, kc} ℓf (((7 : Nat) : Measure) + (μfi + μd))
    $$ [] HK HG with ⟨%g0, %hg0, HK, HG, Kg0, Ag0, Fg0, #Wg0⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add g0 _ _ _).mp $$ Fg0 with ⟨F0, Fg0⟩
  icases (Obl.fuel_add g0 _ _ _).mp $$ Fg0 with ⟨F0fi, F0d⟩
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ Ffi with Ffi
  imod Obl.fuel_layer_mono g0 (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ F0fi with F0fi
  -- The flag, with fuel `ℵ` for its obligation: `n` is not known yet.
  lwp_bind hl(v(&Flag.init) #()) HT
  iapply hfi i (({kl, kc} : OblIds).insert g0) (.obl g0) ∅ ∅ ℓf ℵ _ $$ [HT HG Ffi F0fi Kg0]
  · iframe HT HG Kg0
    isplitl [Ffi F0fi]
    · iapply (OblIds.bigSepS_insert hg0).mpr
      iframe
    · iapply Par.le_obl (ℓq := ℓf) g0 (Ordinals.Ordinal.le_refl _) $$ Wg0
  iintro %x %k ⟨HT, HG, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  -- Keep the commitment: the flag and the task queue exist.
  imod finallyI_discharge_mupd (E := ⊤) (.thread i) (({kl, kc} : OblIds).insert g0)
    (fun _ _ => CoPset.mem_full) (by simp) $$ HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · isplitl
    · iexists x, k, ℓf
      iexact Hflag
    · iexists ql, γ, ℓq
      iexact ITQ
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ (({kl, kc} : OblIds).insert g0).erase kc ↔ z ∈ ({kl} : OblIds).insert g0 := by
    intro z
    simp at hg0 ⊢
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HF := Obl.fuels_subset _ (B := {kl}) (fun z hz => by simp_all) $$ HF
  icases Obl.fuels_add 7 90 _ $$ HF with ⟨HF7, HF⟩
  ihave HF7 := Obl.fuels_insert _ g0 ℓf _ $$ F0 HF7
  lwp_step HT HG HF7
  lwp_step HT HG HF7
  lwp_expr_simp
  -- Choose `n`.
  lwp_bind hl(chooseNat()) HT
  icases Obl.fuels_add 1 4 _ $$ HF7 with ⟨HF1, HF7⟩
  iapply lwp_chooseNat (G := ({kl} : OblIds).insert g0) (R := ∅) hi $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨HG, -⟩⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF7
  lwp_step HT HG HF7
  lwp_expr_simp
  lwp_step HT HG HF7
  lwp_step HT HG HF7
  lwp_expr_simp
  -- The task, with the flag's obligation `k` and fuel `n` for it.
  lwp_bind hl(v(&decrReentrant) v(&(vArg ql x n))) HT
  have hg0' : g0 ∉ ({kl} : OblIds) := fun h => hg0 (by simp_all)
  ihave Fd := BigSepS.bigSepS_subseteq (Y := ({kl} : OblIds)) (fun z hz => by simp_all) $$ Fd
  imod Obl.fuel_layer_mono_set {kl} μd one_le_ℓf_succ $$ Fd with Fd
  imod Obl.fuel_layer_mono g0 μd one_le_ℓf $$ F0d with F0d
  imod Obl.fuel_mono k ℓf (μ₁ := (((n : Int).toNat : Nat) : Measure))
    (Ordinals.Ordinal.le_of_lt (Measure.rep_embed_lt_rep_large _ _ _)) $$ Fk with Fk
  iapply hd i (({kl} : OblIds).insert g0) (.obl g0) k ((∅ : OblIds).insert k) γ (vArg ql x n) _
    $$ [HT HK HG Fd F0d Kg0 Hkk Fk Htk]
  · iframe HT HK HG Kg0 Hkk
    isplitl [Fd F0d]
    · iapply (OblIds.bigSepS_insert hg0').mpr
      iframe
    isplitr
    · ipureintro
      exact Std.ExtTreeSet.mem_insert_self
    iexists ql, x, n
    iframe Fk Htk
    isplitr
    · ipureintro
      rfl
    unfold isDecrReentrant
    iexists ql, x, n
    isplitr
    · ipureintro
      rfl
    iframe Hflag ITQ
  iintro ⟨HT, HK, HG, Kg0⟩
  -- The container is empty: discharge it.
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 Std.ExtTreeSet.mem_insert_self $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HG D0 with HG
  have hg0e : ∀ z, z ∈ (({kl} : OblIds).insert g0).erase g0 ↔ z ∈ ({kl} : OblIds) := by
    intro z
    simp at hg0' ⊢
    grind
  ihave HG := Th.carriers_congr hg0e $$ HG
  ihave HK := Par.kids_congr hg0e $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- Wait for the flag, above its layer.
  lwp_bind hl(v(&Flag.wait) #x) HT
  ihave Ffw := BigSepS.bigSepS_subseteq (Y := ({kl} : OblIds)) (fun z hz => by simp_all) $$ Ffw
  iapply hfw i x {kl} k ℓf _ $$ [HT HG Ffw]
  · iframe HT HG Ffw
    iexact Hflag
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  iapply lwp_value_mupd'.mpr
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    rfl

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) (μ : Measure) : IProp GF :=
  iprop(∃ kl kc : OblId, finallyI returnN kl 1 (exits v1 @ i) ∗
    finallyI flagN kc 1 (flagAndQueue Γ) ∗
    (thActive i ∗ thKids i {kl, kc} ∗ thCarriers i {kl, kc} ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗
      ⌜kl ≠ kc⌝ ∗ [∗set] g ∈ ({kl, kc} : OblIds), Obl.fuel g ℓf.succ μ))

instance mainRes_hasRank (i : ThreadId) (μ : Measure) :
    HasRank (mainRes Γ i μ)
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero))))) := by
  unfold mainRes
  exact inferInstance

/-- From the main thread's token, its running handle, its empty set of children and its empty
bill: its commitments, and its `lWP` from them. -/
theorem main_pre (hΓ : ∀ c, decrClaim c ⊢ Γ c) (hrun : ClaimsRun (taskRank Flag.spec) Γ)
    (i : ThreadId) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    (threadExpr i [] hl(v(&main) #()) : IProp GF)
      ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ μ : Measure, mainRes Γ i μ ∗
        (mainRes Γ i μ -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  obtain ⟨μ, hmain⟩ := main_spec Γ hΓ hrun
  iintro HT HA HK HG
  imod finallyI_alloc (E := ⊤) (.thread i) ∅ ∅ ℓf.succ μ $$ [] HK HG with
    ⟨%kl, -, HK, HG, Hkl, Fkl, -, Akl⟩
  · iapply Par.le_thread
  imod Akl $$ %⊤ %returnN %(exits v1 @ i) %_ %inferInstance with Ul
  imod finallyI_alloc (E := ⊤) (.thread i) _ _ ℓf.succ μ $$ [] HK HG with
    ⟨%kc, %hkc, HK, HG, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %flagN %(flagAndQueue Γ) %_ %inferInstance with Uc
  have hne : kl ≠ kc := by
    rintro rfl
    exact hkc Std.ExtTreeSet.mem_insert_self
  imodintro
  iexists μ
  have hpair : ∀ z, z ∈ (((∅ : OblIds).insert kl).insert kc) ↔ z ∈ ({kl, kc} : OblIds) := by
    intro z
    simp
    grind
  isplitl [Ul Uc HA HK HG Hkl Hkc Fkl Fkc]
  · unfold mainRes
    iexists kl, kc
    iframe Ul Uc HA Hkl Hkc
    isplitl [HK]
    · iapply Par.kids_congr hpair $$ HK
    isplitl [HG]
    · iapply Th.carriers_congr hpair $$ HG
    isplitr
    · ipureintro
      exact hne
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kl, %kc, HFl, HFc, HA, HK, HG, Hkl, Hkc, %hne, HF⟩
  imodintro
  iapply hmain i kl kc hi $$ [HT HA HK HG HF Hkl Hkc HFl HFc]
  · iframe
    ipureintro
    exact hne
  iintro %v ⟨-, Hd⟩
  iexact Hd

end Spec

/-! ## The guarantee -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [QueueG GF] [FairChoices Idx] (Γ : QueueKey → IProp GF)

/-- A task queue exists: its value is trace-visible, its ghost names and layer are not. -/
theorem guar_exists_isTaskQueue :
    ⊢@{IProp GF} iprop(∃ (ql : Val) (γ : QueueName) (ℓ : Layer),
      isTaskQueue Γ ql γ ℓ) ⊨ₜ (∃ₜ ql : Val, taskQueueTrSpec ql) := by
  iapply guarAt_exists
  iintro %ql
  iapply guarAt_exists_ghost
  iintro %γ
  iapply guarAt_exists_ghost
  iintro %ℓ
  iapply TaskQueue.guar_isTaskQueueOf

/-- Inferred (`IntoGuarAt`), with the guarantees of the flag and of the task queue as instances:
the flag's location and the queue are trace-visible, the names and layers ghost. -/
theorem guar_mainRes (i : ThreadId) (μ : Measure) :
    ⊢@{IProp GF} mainRes Γ i μ ⊨ₜ gMain Flag.flagTrSpec i := by
  have : IntoGuarAt (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero))))
      (flagAndQueue Γ) ((∃ₜ x : Loc, flagTrSpec x) ∧ₜ
        (∃ₜ ql : Val, taskQueueTrSpec ql)) := inferInstance
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy

The knowledge is given at every instance of the closed world: the adequacy theorems choose the
instances. -/

section Adequacy
variable
  (Γ : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
    QueueKey → IProp ExGF)

/-- The initial resources and the `lWP` of the main thread, in the closed world (the common
part of the adequacy proofs). -/
theorem init
    (hΓ : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx]
      (c : QueueKey), decrClaim c ⊢ Γ c)
    (hrun : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      ClaimsRun (taskRank (Flag.spec (GF := ExGF))) Γ)
    {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [TemporalGS Exp State Empty ExGF]
    [FairChoices Idx] (hs : HeapStateGS ExGF)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ 0) :
    letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
    ([∗list] j ↦ e ∈ tp0, threadExpr j [] e) ⊢
      ([∗list] j ∈ List.range tp0.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m ∃ μ : Measure, mainRes (GF := ExGF) Γ 0 μ ∗
        (mainRes Γ 0 μ -∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp0,
            lWP e @ j; ⊤ {{ lwp.liftTerm j (mainPost (GF := ExGF)) }}) := by
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  iintro HT HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HG⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre Γ hΓ hrun 0 hi $$ HT HA HK HG with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists μ
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is always `0` until `1`, or `1`, and a task queue gets created whose lock
makes release progress. -/
theorem adequacy
    (hΓ : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx]
      (c : QueueKey), decrClaim c ⊢ Γ c)
    (hrun : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      ClaimsRun (taskRank (Flag.spec (GF := ExGF))) Γ)
    (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 (gMain _ 0) (rMain 0 ∧ₜ rQueue)
    (gMain_external_subset 0) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init Γ hΓ hrun hs nofun $$ HT HG with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes Γ 0 μ, HasRank.fits⟩
  isplitr
  · iapply guar_mainRes Γ
  iframe

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem safety_adequacy
    (hΓ : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx]
      (c : QueueKey), decrClaim c ⊢ Γ c)
    (hrun : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      ClaimsRun (taskRank (Flag.spec (GF := ExGF))) Γ)
    (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init Γ hΓ hrun hs nofun $$ HT HG with ⟨%μ, HP, Hwp⟩
  iapply Hwp $$ HP

/-- Liveness and safety together, over the same fair behaviors. -/
theorem liveness_safety
    (hΓ : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx]
      (c : QueueKey), decrClaim c ⊢ Γ c)
    (hrun : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      ClaimsRun (taskRank (Flag.spec (GF := ExGF))) Γ)
    (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨adequacy Γ hΓ hrun τ hbeh hfair hpos hinit,
    safety_adequacy Γ hΓ hrun τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.QueueClient
