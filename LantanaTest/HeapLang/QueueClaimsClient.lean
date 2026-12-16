/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.HeapLang.QueueClient

/-! # The reentrant client of the task queue, with known claims

The client of `LantanaTest.HeapLang.QueueClient` at what is known of the claims of tasks
(`QueueClaims.known`): the claims of the tasks are valid at every knowledge that holds them, since
their body is a plain `lWP` (`decrClaim_valid`, by `QueueClient.decrClaim_lwp`), so they are known
by coinduction (`decrClaim_known`), and what is known runs (`QueueClaims.known_lwp`). The handle,
the direct run of the task, the main thread and the trace theorems are those of the client at
that knowledge (`decrReentrant_spec`, `main_spec`, `adequacy`, `safety_adequacy`,
`liveness_safety`). -/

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
open LantanaTest.HeapLang.QueueClient (decrClaim decrClaim_lwp)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-! ## The task -/

section Task
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] [TicketLockG GF] [QueueG GF]

theorem fitsAll_decrClaim : FitsAll (taskRank GF) (decrClaim (GF := GF)) := fun _ => by
  unfold decrClaim
  exact HasRank.fits

/-- **The claims of the tasks are valid** at every knowledge that holds them: their body is a
plain `lWP` (`decrClaim_lwp`). -/
theorem decrClaim_valid (G : QueueKey → IProp GF) (hG : ∀ c, decrClaim c ⊢ G c)
    (c : QueueKey) :
    decrClaim c ⊢ (queueClaims (taskRank GF)).valid .NotStuck ∅ G c := by
  refine lwp.Claims.valid_of_lwp fun i => ?_
  rw [queueClaims_pre]
  exact (sep_mono_right sep_exists_right.1).trans
    (sep_exists_left.1.trans (exists_elim fun γ => decrClaim_lwp G hG c γ i))

/-- **The claims of the tasks are known** from their resources, by coinduction. -/
theorem decrClaim_known (c : QueueKey) : decrClaim c ⊢ known (taskRank GF) c :=
  lwp.Claims.knownAt_coind fitsAll_decrClaim (fun G _ hG c => decrClaim_valid G hG c) c

end Task

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF]

/-- The handle of a queue whose tasks are the plain judgment or the claims that are known. -/
abbrev isTaskQueue (ql : Val) (γ : QueueName) (ℓ : Layer) : IProp GF :=
  isClaimQueue (taskRank GF) (known (taskRank GF)) ql γ ℓ

/-- The persistent part of the task's argument: the flag and the task queue. -/
def isDecrReentrant (arg : Val) (γ : QueueName) (k : OblId) : IProp GF :=
  iprop(∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∧ isFlag x k ℓf ∗
    isTaskQueue ql γ ℓq)

instance isDecrReentrant_persistent (arg : Val) (γ : QueueName) (k : OblId) :
    Persistent (isDecrReentrant (GF := GF) arg γ k) := by
  unfold isDecrReentrant; infer_instance

/-- The reentrant task, run directly from the handle of its queue: the claim of its run is known
from its resource (`decrClaim_known`). -/
theorem decrReentrant_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds)
    (p : Parent) (k : OblId) (K : OblIds) (γ : QueueName) (arg : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&decrReentrant) v(&arg)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗
          (∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∗
            Obl.fuel k ℓf (n.toNat : Measure) ∗ flagTk x k ∗ isDecrReentrant arg γ k) }}}
        hl(v(&decrReentrant) v(&arg)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} :=
  QueueClient.decrReentrant_spec _ decrClaim_known (known_lwp _)

/-- What the main thread commits to: a flag and a task queue exist. -/
abbrev flagAndQueue : IProp GF :=
  iprop((∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
    (∃ (ql : Val) (γ : QueueName) (ℓ : Layer), isTaskQueue ql γ ℓ))

instance flagAndQueue_hasRank :
    HasRank (flagAndQueue (GF := GF))
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero)))) := by
  unfold flagAndQueue
  exact inferInstance

/-- On a thread with no fair choice, `main` returns `1` and keeps its commitment to create a flag
and a task queue. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kl kc : OblId),
    (∀ f : Idx, (FairChoices.choice f).thread ≠ i) →
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kl, kc} ∗
          thCarriers i {kl, kc} ∗ ([∗set] g ∈ ({kl, kc} : OblIds), Obl.fuel g ℓf.succ μ) ∗
          ⌜kl ≠ kc⌝ ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kl 1 (exits v1 @ i) ∗
          finallyI flagN kc 1 flagAndQueue }}}
        hl(v(&main) #()) @ i
      l{{{ (v : Val), RET v; threadExpr i [] hl(&v) ∗
        lwp.liftTerm i (fun _ v => iprop(⌜v = v1⌝)) v }}} :=
  QueueClient.main_spec _ decrClaim_known (known_lwp _)

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) (μ : Measure) : IProp GF :=
  iprop(∃ kl kc : OblId, finallyI returnN kl 1 (exits v1 @ i) ∗ finallyI flagN kc 1 flagAndQueue ∗
    (thActive i ∗ thKids i {kl, kc} ∗ thCarriers i {kl, kc} ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗
      ⌜kl ≠ kc⌝ ∗ [∗set] g ∈ ({kl, kc} : OblIds), Obl.fuel g ℓf.succ μ))

instance mainRes_hasRank (i : ThreadId) (μ : Measure) :
    HasRank (mainRes (GF := GF) i μ)
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero))))) := by
  unfold mainRes
  exact inferInstance

/-- From the main thread's token, its running handle, and its empty node and bill: its
commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    (threadExpr i [] hl(v(&main) #()) : IProp GF)
      ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ μ : Measure, mainRes i μ ∗
        (mainRes i μ -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) :=
  QueueClient.main_pre _ decrClaim_known (known_lwp _) i hi

end Spec

/-! ## The guarantee -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [QueueG GF] [FairChoices Idx]

/-- A task queue exists: its value is trace-visible, its ghost names and layer are not. -/
theorem guar_exists_isTaskQueue :
    ⊢@{IProp GF} iprop(∃ (ql : Val) (γ : QueueName) (ℓ : Layer),
      isTaskQueue ql γ ℓ) ⊨ₜ (∃ₜ ql : Val, taskQueueTrSpec ql) :=
  QueueClient.guar_exists_isTaskQueue _

/-- Inferred (`IntoGuarAt`), with the guarantees of the flag and of the task queue as instances:
the flag's location and the queue are trace-visible, the names and layers ghost. -/
theorem guar_mainRes (i : ThreadId) (μ : Measure) :
    ⊢@{IProp GF} mainRes i μ ⊨ₜ gMain i :=
  QueueClient.guar_mainRes _ i μ

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- The initial resources and the `lWP` of the main thread, in the closed world (the common
part of the adequacy proofs). -/
theorem init {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [TemporalGS Exp State Empty ExGF]
    [FairChoices Idx] (hs : HeapStateGS ExGF)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ 0) :
    letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
    ([∗list] j ↦ e ∈ tp0, threadExpr j [] e) ⊢
      ([∗list] j ∈ List.range tp0.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m ∃ μ : Measure, mainRes (GF := ExGF) 0 μ ∗
        (mainRes 0 μ -∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp0,
            lWP e @ j; ⊤ {{ lwp.liftTerm j (mainPost (GF := ExGF)) }}) :=
  QueueClient.init (known (taskRank ExGF)) decrClaim_known (known_lwp _) hs hi

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` and then `1`, and a task queue gets created whose lock
makes release progress. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ :=
  QueueClient.adequacy (known (taskRank ExGF)) decrClaim_known (known_lwp _) τ hbeh hfair hpos
    hinit

/--
info: 'LantanaTest.HeapLang.QueueClaimsClient.adequacy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  QueueClient.safety_adequacy (known (taskRank ExGF)) decrClaim_known (known_lwp _) τ hbeh hfair
    hpos hinit

/--
info: 'LantanaTest.HeapLang.QueueClaimsClient.safety_adequacy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

/-- Liveness and safety together, over the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rQueue τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨adequacy τ hbeh hfair hpos hinit,
    safety_adequacy τ hbeh hfair hpos hinit⟩

/--
info: 'LantanaTest.HeapLang.QueueClaimsClient.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

/-- The joint theorem has the statement of the linked client's. -/
example : type_of% @liveness_safety = type_of% @TaskQueueClient.liveness_safety := rfl

end Adequacy

end LantanaTest.HeapLang.QueueClaimsClient
