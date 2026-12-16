/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.HeapLang.QueueClient

/-! # The task queue with providers that only submit

The reentrant client of `LantanaTest.HeapLang.QueueClient` at the knowledge `decrClaim` itself:
a task that puts its successor only submits it (`QueueClient.isTask_decrReentrant`), so the
queue's family is that of the captures of its provider, which runs by the provider's body proof
(`runs_decrClaim`, by `QueueEnvelope.runs_of_lwp`); no knowledge is built and nothing is proved by
coinduction (`decrReentrant_spec`, `main_spec`, `adequacy`, `safety_adequacy`,
`liveness_safety`). Two independent providers on one queue: the reentrant task and a task that
submits it (`submitDecr`, `submitClaim`), which knows of the first only that its captures are in
the family (`submitClaim_lwp`); their sum (`linkedClaim`) runs (`runs_linkedClaim`, by
`QueueEnvelope.runs_or`), and both submit into it (`isTask_linkedClaim_decrReentrant`,
`isTask_linkedClaim_submitDecr`). -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.QueueProviders

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Flag (flagTk v1)
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.TaskQueue (Runs putMeasure)
open Lantana.HeapLang.Examples.TaskQueueClient (decrReentrant main vArg returnN flagN ℓq ℓf
  ℓq_cond taskRank decrRes mainPost rMain rQueue tp0 σ0)
open LantanaTest.HeapLang.QueueEnvelope (QueueKey RunData runRes retRes taskFamily isClaimQueue
  runs_of_lwp runs_or isTask_taskFamily)
open LantanaTest.HeapLang.QueueClient (decrClaim decrClaim_lwp isTask_decrReentrant
  isDecrReentrant flagAndQueue mainRes)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-! ## The reentrant client -/

section Client
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF]

/-- **Execution.** The family of the captures of the reentrant task runs, by its body proof
(`QueueClient.decrClaim_lwp`). -/
theorem runs_decrClaim (q : Val) (γ : QueueName) (ℓ : Layer) :
    Runs (taskRank GF) (taskFamily decrClaim q ℓ) q γ ℓ :=
  runs_of_lwp _ _ (decrClaim_lwp decrClaim fun _ => .rfl) q γ ℓ

/-- The reentrant task, run directly from the handle of its queue. -/
theorem decrReentrant_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds)
    (p : Parent) (k : OblId) (K : OblIds) (γ : QueueName) (arg : Val) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&decrReentrant) v(&arg)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 1 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗
          oblKids k ∅ ∗
          (∃ (ql : Val) (x : Loc) (n : Int), ⌜arg = vArg ql x n⌝ ∗
            Obl.fuel k ℓf (n.toNat : Measure) ∗ flagTk x k ∗
            isDecrReentrant decrClaim arg γ k) }}}
        hl(v(&decrReentrant) v(&arg)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K \ {k}) }}} :=
  QueueClient.decrReentrant_spec _ (fun _ => .rfl) (decrClaim_lwp decrClaim fun _ => .rfl)

/-- On a thread with no fair choice, `main` returns `1` and keeps its commitment to create a flag
and a task queue. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kl kc : OblId),
    (∀ f : Idx, (FairChoices.choice f).thread ≠ i) →
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kl, kc} ∗
          thCarriers i {kl, kc} ∗ ([∗set] g ∈ ({kl, kc} : OblIds), Obl.fuel g ℓf.succ μ) ∗
          ⌜kl ≠ kc⌝ ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kl 1 (exits v1 @ i) ∗
          finallyI flagN kc 1 (flagAndQueue decrClaim) }}}
        hl(v(&main) #()) @ i
      l{{{ (v : Val), RET v; threadExpr i [] hl(&v) ∗
        lwp.liftTerm i (fun _ v => iprop(⌜v = v1⌝)) v }}} :=
  QueueClient.main_spec _ (fun _ => .rfl) (decrClaim_lwp decrClaim fun _ => .rfl)

/-- From the main thread's token, its running handle, and its empty node and bill: its
commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    (threadExpr i [] hl(v(&main) #()) : IProp GF)
      ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ μ : Measure, mainRes decrClaim i μ ∗
        (mainRes decrClaim i μ -∗
          |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) :=
  QueueClient.main_pre _ (fun _ => .rfl) (decrClaim_lwp decrClaim fun _ => .rfl) i hi

end Client

/-! ## Adequacy -/

section Adequacy

/-- The initial resources and the `lWP` of the main thread, in the closed world. -/
theorem init {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [TemporalGS Exp State Empty ExGF]
    [FairChoices Idx] (hs : HeapStateGS ExGF)
    (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ 0) :
    letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
    ([∗list] j ↦ e ∈ tp0, threadExpr j [] e) ⊢
      ([∗list] j ∈ List.range tp0.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m ∃ μ : Measure, mainRes (GF := ExGF) decrClaim 0 μ ∗
        (mainRes decrClaim 0 μ -∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp0,
            lWP e @ j; ⊤ {{ lwp.liftTerm j (mainPost (GF := ExGF)) }}) :=
  QueueClient.init decrClaim (fun _ => .rfl) (decrClaim_lwp decrClaim fun _ => .rfl) hs hi

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` and then `1`, and a task queue gets created whose lock
makes release progress. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rQueue τ :=
  QueueClient.adequacy decrClaim (fun _ => .rfl) (decrClaim_lwp decrClaim fun _ => .rfl) τ hbeh
    hfair hpos hinit

/--
info: 'LantanaTest.HeapLang.QueueProviders.adequacy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  QueueClient.safety_adequacy decrClaim (fun _ => .rfl) (decrClaim_lwp decrClaim fun _ => .rfl)
    τ hbeh hfair hpos hinit

/--
info: 'LantanaTest.HeapLang.QueueProviders.safety_adequacy' depends on axioms:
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
info: 'LantanaTest.HeapLang.QueueProviders.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

/-- The joint theorem has the statement of the library client's (`TaskQueueClient`). -/
example : type_of% @liveness_safety = type_of% @TaskQueueClient.liveness_safety := rfl

end Adequacy

/-! ## Two providers on one queue -/

/-- `λ a, let q := fst (fst a); TaskQueue.putTask q decrReentrant a`: submits the reentrant task
at its argument to the queue of that argument. -/
def submitDecr : Val :=
  hl_val(λ a, let q := fst(fst(a)); v(&TaskQueue.putTask) q v(&decrReentrant) a)

section Providers
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx] [QueueG GF]

/-- The measure of the submitter. -/
abbrev submitMeasure : Measure := 100 + putMeasure (taskRank GF)

/-- The claim of the submitter at `n` for the run `x` of the worker: it returns `()`. -/
abbrev submitKey (q : Val) (z : Loc) (k : OblId) (n : Int) (x : RunData) : QueueKey :=
  ⟨q, ℓq, ⟨submitDecr, vArg q z n, {k}, 1, submitMeasure (GF := GF)⟩, x, (· = hl_val(#()))⟩

/-- The claims of the submitter, held by one unit of fuel of `k` for the submission and the
resource of the task it submits. -/
def submitClaim (c : QueueKey) : IProp GF :=
  iprop(∃ (z : Loc) (k : OblId) (n : Int), ⌜c = submitKey (GF := GF) c.q z k n c.x⌝ ∗
    Obl.fuel k ℓf 1 ∗ decrRes k z n)

/-- **Submission of the submitter** into the family of every knowledge that holds its claims,
from its resource alone. -/
theorem isTask_submitDecr (G : QueueKey → IProp GF) (hG : ∀ c, submitClaim c ⊢ G c) (q : Val)
    (z : Loc) (k : OblId) (n : Int) :
    Obl.fuel k ℓf 1 ∗ decrRes k z n ⊢
      Task.isTask (taskRank GF) (taskFamily G q ℓq) ℓq submitDecr (vArg q z n) {k} :=
  isTask_taskFamily (taskRank GF) G q ℓq ⟨submitDecr, vArg q z n, {k}, 1, submitMeasure (GF := GF)⟩
    (· = hl_val(#())) HasRank.fits ℓq_cond fun x => by
      refine BIBase.Entails.trans ?_ (hG (submitKey (GF := GF) q z k n x))
      unfold submitClaim
      iintro H
      iexists z, k, n
      iframe H
      ipureintro
      rfl

/-- **The body of the submitter**, a plain `lWP` at every knowledge that holds the claims of the
reentrant task: it puts the task at `n`, submitted from its resource
(`QueueClient.isTask_decrReentrant`), moving `k` into the queue with the unit of fuel it holds. -/
theorem submitClaim_lwp (G : QueueKey → IProp GF) (hG : ∀ c, decrClaim c ⊢ G c) (c : QueueKey)
    (γ : QueueName) (i : ThreadId) :
    submitClaim c ∗ isClaimQueue (taskRank GF) G c.q γ c.ℓ ∗ runRes c i ⊢
      lWP c.expr @ i; ⊤ {{ retRes c i }} := by
  obtain ⟨q, ℓ, d, x, ret⟩ := c
  unfold submitClaim runRes
  iintro ⟨⟨%z, %k, %n, %hc, Fk1, HD⟩, #IQ, HT, HKi, HG, HF, HK, %hK⟩
  dsimp only at hc
  cases hc
  icases (Obl.fuel_add_set x.H _ 100 (putMeasure (taskRank GF))).mp $$ HF with ⟨HF, Fp⟩
  ihave HF := Obl.fuels_init x.H 100 _ $$ HF
  unfold submitDecr
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  iapply TaskQueue.putTask_spec_putMeasure (taskRank GF) (taskFamily G q ℓq) i x.H x.p x.T {k}
    γ ℓq q decrReentrant (vArg q z n) x.ctx $$ [HT HKi HG Fp HK Fk1 HD]
  · iframe HT HKi HG Fp HK IQ
    isplitr
    · ipureintro
      exact hK
    isplitl [Fk1]
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact Fk1
    iapply isTask_decrReentrant G hG q z k n $$ HD
  · iintro ⟨HT, HKi, HG, HK⟩
    unfold retRes
    iframe
    ipureintro
    rfl

/-- The captures of the two providers. -/
abbrev linkedClaim (c : QueueKey) : IProp GF := iprop(decrClaim c ∨ submitClaim c)

/-- **The linked queue runs**, by the body proofs of its two providers. -/
theorem runs_linkedClaim (q : Val) (γ : QueueName) (ℓ : Layer) :
    Runs (taskRank GF) (taskFamily linkedClaim q ℓ) q γ ℓ :=
  runs_or _ decrClaim submitClaim (fun G hG _ => decrClaim_lwp G hG)
    (fun G hG _ => submitClaim_lwp G hG) q γ ℓ

/-- **Submission** of the reentrant task into the linked queue, from its resource. -/
theorem isTask_linkedClaim_decrReentrant (q : Val) (z : Loc) (k : OblId) (n : Int) :
    decrRes k z n ⊢
      Task.isTask (taskRank GF) (taskFamily linkedClaim q ℓq) ℓq decrReentrant (vArg q z n) {k} :=
  isTask_decrReentrant _ (fun _ => or_intro_l) q z k n

/-- **Submission** of the submitter into the linked queue, from its resource. -/
theorem isTask_linkedClaim_submitDecr (q : Val) (z : Loc) (k : OblId) (n : Int) :
    Obl.fuel k ℓf 1 ∗ decrRes k z n ⊢
      Task.isTask (taskRank GF) (taskFamily linkedClaim q ℓq) ℓq submitDecr (vArg q z n) {k} :=
  isTask_submitDecr _ (fun _ => or_intro_r) q z k n

end Providers

end LantanaTest.HeapLang.QueueProviders
