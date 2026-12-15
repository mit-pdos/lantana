/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueClient
public import LantanaTest.HeapLang.QueueClaims

/-! # The reentrant client of the task queue, with known claims

The client of `Lantana.HeapLang.Examples.TaskQueueClient` (same program, measures, layers and
rank of tasks) over the family of claims of `LantanaTest.HeapLang.QueueClaims`: the task at `n`
is the claim `decrKey q z k n x` for every run `x` of the worker, held by its resource
(`decrClaim`, which fits at the rank of tasks). Its body is a plain `lWP` at every knowledge that
holds `decrClaim` (`decrReentrant_lwp`): the task at `n - 1` is submitted
(`QueueClaims.isTask_taskFamily`), not run. So `decrClaim` is known by coinduction
(`decrClaim_known`), the main thread runs the task from the handle (`decrReentrant_spec`) and
creates the queue with the family of what is known (`main_spec`); the trace theorems are those of
the linked client (`adequacy`, `safety_adequacy`, `liveness_safety`). -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.QueueClaimsClient

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Flag (flagTk isFlag isFlagTr flagTrSpec v1)
open Lantana.HeapLang.Examples.TicketLock (TicketLockG releaseProgress)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.TaskQueue (taskQueueTrSpec putMeasure)
open Lantana.HeapLang.Examples.TaskQueueClient (decrReentrant main vArg returnN flagN ℓq ℓf
  ℓq_cond one_le_ℓf one_le_ℓf_succ taskRank decrRes mainPost rMain rQueue gMain
  gMain_external_subset tp0 σ0)
open LantanaTest.HeapLang.QueueClaims
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-! ## The task -/

section Task
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The measure of `Flag.set` (`Flag.set_spec`). -/
abbrev setMeasure : Measure := Classical.choose (Flag.set_spec (GF := GF))

variable [TicketLockG GF] [QueueG GF]

/-- The measure of the task. -/
abbrev decrMeasure : Measure := 100 + (setMeasure (GF := GF) + putMeasure (taskRank GF))

/-- The task at `n` on the queue `q` with the flag `z` and its obligation `k`. -/
abbrev decrData (q : Val) (z : Loc) (k : OblId) (n : Int) : TaskData :=
  ⟨decrReentrant, vArg q z n, {k}, 1, decrMeasure (GF := GF)⟩

/-- The claim of the task at `n` for the run `x` of the worker: it returns `()`. -/
abbrev decrKey (q : Val) (z : Loc) (k : OblId) (n : Int) (x : RunData) : QueueKey :=
  ⟨q, ℓq, decrData (GF := GF) q z k n, x, (· = hl_val(#()))⟩

/-- The claims of the tasks, held by their resources. -/
def decrClaim (c : QueueKey) : IProp GF :=
  iprop(∃ (z : Loc) (k : OblId) (n : Int), ⌜c = decrKey (GF := GF) c.q z k n c.x⌝ ∗
    decrRes k z n)

theorem fitsAll_decrClaim : FitsAll (taskRank GF) (decrClaim (GF := GF)) := fun _ => by
  unfold decrClaim
  exact HasRank.fits

/-- **The body of the task**, a plain `lWP` at every knowledge `G` that holds the claims of the
tasks: with `n ≤ 0` it sets the flag; else it puts the task at `n - 1`, submitted from its
resource as a claim of `G`, moving `k` into the queue at the price of one unit of its fuel. -/
theorem decrReentrant_lwp (G : QueueKey → IProp GF) (hG : ∀ c, decrClaim c ⊢ G c) (q : Val)
    (γ : QueueName) (i : ThreadId) (H : OblIds) (p : Parent) (T : OblIds) (k : OblId) (z : Loc)
    (n : Int) (C : List ECtxItem) (Φ : Val → IProp GF) :
    isClaimQueue (taskRank GF) G q γ ℓq ∗
        threadExpr i C hl(v(&decrReentrant) v(&(vArg q z n))) ∗ thKids i H ∗ thCarriers i H ∗
        ([∗set] g ∈ H, Obl.fuel g 1 (decrMeasure (GF := GF))) ∗ Par.kids p T ∗ ⌜{k} ⊆ T⌝ ∗
        decrRes k z n ∗
        (threadExpr i C hl(#()) ∗ thKids i H ∗ thCarriers i H ∗ Par.kids p (T \ {k}) -∗
          Φ hl_val(#())) ⊢
      lWP hl(v(&decrReentrant) v(&(vArg q z n))) @ i {{ Φ }} := by
  have hs := Classical.choose_spec (Flag.set_spec (GF := GF))
  iintro ⟨#IQ, HT, HKi, HG, HF, HK, %hK, ⟨Fk, Htk, Kk, #Hflag⟩, HΦ⟩
  have hk : k ∈ T := hK k (LawfulSet.mem_singleton.mpr rfl)
  icases (Obl.fuel_add_set H _ 100 (setMeasure + putMeasure (taskRank GF))).mp $$ HF
    with ⟨HF, Fm⟩
  icases (Obl.fuel_add_set H _ setMeasure (putMeasure (taskRank GF))).mp $$ Fm with ⟨Fs, Fp⟩
  ihave HF := Obl.fuels_init H 100 _ $$ HF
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
    imod Obl.fuel_layer_mono_set (ℓ₁ := 0) (ℓ₂ := 1) H setMeasure (Ordinals.Ordinal.zero_le _)
      $$ Fs with Fs
    iapply hs i z H p T k ℓf C $$ [HT HG Fs HK Kk Htk]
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
    iapply TaskQueue.putTask_spec_putMeasure (taskRank GF) (taskFamily G q ℓq) i H p T {k} γ ℓq
      q decrReentrant (vArg q z (n - 1)) C $$ [HT HKi HG Fp HK Fk1 Fk Htk Kk]
    · iframe HT HKi HG Fp HK IQ
      isplitr
      · ipureintro
        exact hK
      isplitl [Fk1]
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact Fk1
      have hD : ∀ x, decrRes k z (n - 1) ⊢ G (decrKey (GF := GF) q z k (n - 1) x) := fun x => by
        refine BIBase.Entails.trans ?_ (hG (decrKey (GF := GF) q z k (n - 1) x))
        unfold decrClaim
        iintro H
        iexists z, k, n - 1
        iframe H
        ipureintro
        rfl
      have hT := isTask_taskFamily (taskRank GF) G q ℓq (decrData (GF := GF) q z k (n - 1))
        (· = hl_val(#())) (P₀ := decrRes k z (n - 1)) HasRank.fits ℓq_cond hD
      iapply hT
      dsimp only [decrRes]
      iframe Fk Htk Kk Hflag
    · iintro ⟨HT, HKi, HG, HK⟩
      iapply HΦ
      iframe

/-- **The claims of the tasks are valid** at every knowledge that holds them: the body is a plain
`lWP` (`decrReentrant_lwp`), which holds at the guarded hypothesis (`lwp_plain`). -/
theorem decrClaim_valid (G : QueueKey → IProp GF) (hG : ∀ c, decrClaim c ⊢ G c)
    (c : QueueKey) :
    decrClaim c ⊢ (queueClaims (taskRank GF)).valid .NotStuck ∅ G c := by
  obtain ⟨q, ℓ, d, x, ret⟩ := c
  refine valid_of_lwp (taskRank GF) G _ fun i => ?_
  rw [queueClaims_pre]
  unfold decrClaim runRes
  iintro ⟨⟨%z, %k, %n, %hc, HD⟩, ⟨%γ, #IQ⟩, HT, HKi, HG, HF, HK, %hK⟩
  dsimp only at hc
  cases hc
  iapply decrReentrant_lwp G hG q γ i x.H x.p x.T k z n x.ctx
  iframe IQ HT HKi HG HF HK HD
  isplitr
  · ipureintro
    exact hK
  iintro ⟨HT, HKi, HG, HK⟩
  unfold retRes
  iframe
  ipureintro
  rfl

/-- **The claims of the tasks are known** from their resources, by coinduction. -/
theorem decrClaim_known (c : QueueKey) : decrClaim c ⊢ known (taskRank GF) c :=
  lwp.Claims.knownAt_coind fitsAll_decrClaim (fun G _ hG c => decrClaim_valid G hG c) c

end Task

end LantanaTest.HeapLang.QueueClaimsClient
