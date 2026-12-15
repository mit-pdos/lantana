/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueue
public import Lantana.ProgramLogic.Combined.Claims

/-! # The task queue with known claims

The tasks of a queue as claims (`queueClaims`, keyed by `QueueKey`, at the decoder of the world):
the family of a queue is the plain judgment or the envelope of the claims held at a knowledge `G`
(`taskFamily G q ℓ`, `envelope G q ℓ`), and the precondition of a claim holds the queue's handle
at that family (`isClaimQueue`). What is known at the rank `r` (`known r`) runs with the handle
(`runs_known`); a capture that fits at `r` and entails the claim of a task for every run of the
worker is a task of the family (`isTask_envelope`, `isTask_taskFamily`), and so is an ordinary
floored task (`isTask_lwpFamily`). A claim that only submits is valid by a plain `lWP`
(`valid_of_lwp`). -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.QueueClaims

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples
open Lantana.HeapLang.Examples.Queue (QueueG QueueName)
open Lantana.HeapLang.Examples.TicketLock (TicketLockG)
open Lantana.HeapLang.Examples.TaskQueue (isTaskQueueOf Runs)
open Lantana.HeapLang.Examples.Task (isTask taskAt lwpFamily)
open scoped Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-! ## Keys -/

/-- A stored task: the call `f a`, the obligations `B` it discharges, and the layer and measure
of the fuel it is run with. -/
structure TaskData where
  f : Val
  a : Val
  B : OblIds
  ℓt : Layer
  μ : Measure

/-- What the worker chooses when it runs a task: the bill `H` of its thread, the parent `p`, the
children `T` of the parent and the evaluation context `ctx`. -/
structure RunData where
  H : OblIds
  p : Parent
  T : OblIds
  ctx : List ECtxItem

/-- A claim about a task of the queue `q` at layer `ℓ`, for one run of the worker, whose result
satisfies `ret`. -/
structure QueueKey where
  q : Val
  ℓ : Layer
  d : TaskData
  x : RunData
  ret : Val → Prop

/-- The expression of a claim: the call of its task. -/
abbrev QueueKey.expr (c : QueueKey) : Exp := hl(v(&c.d.f) v(&c.d.a))

/-! ## The envelope -/

section Envelope
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

/-- What the worker gives a task: the thread's expression, node, bill and fuel, and the parent
with the task's obligations among its children (the precondition of `Task.taskAt`). -/
def runRes (c : QueueKey) (i : ThreadId) : IProp GF :=
  iprop(threadExpr i c.x.ctx c.expr ∗ thKids i c.x.H ∗ thCarriers i c.x.H ∗
    ([∗set] g ∈ c.x.H, Obl.fuel g c.d.ℓt c.d.μ) ∗ Par.kids c.x.p c.x.T ∗ ⌜c.d.B ⊆ c.x.T⌝)

/-- What a task gives back: its result satisfies `ret`, and the thread's expression, node and
bill, and the parent without the task's obligations. -/
def retRes (c : QueueKey) (i : ThreadId) (v : Val) : IProp GF :=
  iprop(⌜c.ret v⌝ ∗ threadExpr i c.x.ctx hl(v(&v)) ∗ thKids i c.x.H ∗ thCarriers i c.x.H ∗
    Par.kids c.x.p (c.x.T \ c.d.B))

/-- The envelope of the claims held at `G` for the queue `q` at layer `ℓ`: a run of a claim at
`⊤`, from what the worker gives it, whose result gives the postcondition. -/
def envelope (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) : lwp.Hyp Exp Val GF :=
  fun (i, E, e, Φ) => iprop(∃ c : QueueKey, ⌜c.q = q ∧ c.ℓ = ℓ ∧ E = ⊤ ∧ c.expr = e⌝ ∗ G c ∗
    runRes c i ∗ ∀ v, retRes c i v -∗ Φ v)

/-- The family of the queue's tasks: the plain judgment or the envelope of the claims held at
`G`. -/
def taskFamily (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) : lwp.Hyp Exp Val GF :=
  fun y => iprop(lwpFamily y ∨ envelope G q ℓ y)

theorem envelope_le_taskFamily (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) :
    envelope G q ℓ ≤ taskFamily G q ℓ :=
  Lattice.pi_le_iff_entails.2 fun _ => or_intro_r

/-- The plain judgment is in the family: the premise of the ordinary submissions
(`TaskQueueUse.putTask_set`). -/
theorem lwpFamily_le_taskFamily (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) :
    lwpFamily ≤ taskFamily G q ℓ :=
  Lattice.pi_le_iff_entails.2 fun _ => or_intro_l

variable [TicketLockG GF] [QueueG GF] (r : GF.I)

/-- The handle of a queue whose tasks are in the family of `G`. -/
abbrev isClaimQueue (G : QueueKey → IProp GF) (q : Val) (γ : QueueName) (ℓ : Layer) :
    IProp GF :=
  isTaskQueueOf r (taskFamily G q ℓ) q γ ℓ

/-- The claims of tasks: at the decoder of the world and at `⊤`, a claim runs its task from the
handle of its queue (for some ghost name) and what the worker gives it. -/
def queueClaims : lwp.Claims Exp Val (IProp GF) GF.Labels QueueKey where
  dec _ := inferInstance
  mask _ := ⊤
  expr c := c.expr
  pre G c i := iprop((∃ γ, isClaimQueue r G c.q γ c.ℓ) ∗ runRes c i)
  post _ c i := retRes c i

theorem queueClaims_pre (G : QueueKey → IProp GF) (c : QueueKey) (i : ThreadId) :
    (queueClaims r).pre G c i = iprop((∃ γ, isClaimQueue r G c.q γ c.ℓ) ∗ runRes c i) :=
  rfl

/-- What is known of the claims of tasks at the rank `r`. -/
abbrev known : QueueKey → IProp GF := (queueClaims r).knownAt r .NotStuck ∅

end Envelope

/-! ## Execution and submission -/

section Lemmas
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
  [TicketLockG GF] [QueueG GF] (r : GF.I)

/-- A claim that is known runs, from the handle of its queue and what the worker gives it. -/
theorem known_lwp (c : QueueKey) (γ : QueueName) (i : ThreadId) :
    known r c ∗ isClaimQueue r (known r) c.q γ c.ℓ ∗ runRes c i ⊢
      lWP c.expr @ i; ⊤ {{ retRes c i }} := by
  refine BIBase.Entails.trans ?_ ((lwp.Claims.knownAt_consistent (A := queueClaims r) (b := r)
    (s := .NotStuck) (J := ∅)).client c i)
  rw [queueClaims_pre]
  iintro ⟨HK, #IQ, HR⟩
  iframe HK HR
  iexists γ
  iexact IQ

/-- **Execution.** The family of what is known runs with the handle of its queue: the plain
judgment by itself, the envelope by `known_lwp`. -/
theorem runs_known (q : Val) (γ : QueueName) (ℓ : Layer) :
    Runs r (taskFamily (known r) q ℓ) q γ ℓ := by
  intro i E e Φ
  dsimp only [taskFamily, lwpFamily, envelope]
  iintro ⟨#IQ, H | ⟨%c, %h, HK, HR, HΦ⟩⟩
  · iexact H
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  iapply lwp_wand $$ [HK HR] HΦ
  iapply known_lwp r c γ i
  iframe HK HR IQ

/-- **A claim that only submits** is valid at `G` when its body is a plain `lWP` from its
precondition (`lwp_plain`): it runs no claim of `G`. -/
theorem valid_of_lwp (G : QueueKey → IProp GF) (c : QueueKey) {P : IProp GF}
    (h : ∀ i : ThreadId,
      P ∗ (queueClaims r).pre G c i ⊢ lWP c.expr @ i; ⊤ {{ retRes c i }}) :
    P ⊢ (queueClaims r).valid .NotStuck ∅ G c :=
  forall_intro fun i => wand_intro ((h i).trans lwp_plain)

omit [InvGS GF] [FairChoices Idx] [TicketLockG GF] [QueueG GF] in
/-- **Submission.** A capture `P₀` that fits at `r` and entails the claim of the task `d` for
every run of the worker is a task of the envelope of `G`, for every knowledge `G`. -/
theorem isTask_envelope (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) (d : TaskData)
    (ret : Val → Prop) {P₀ : IProp GF} (hP₀ : Fits r P₀) (hℓ : d.ℓt < ℓ)
    (hG : ∀ x, P₀ ⊢ G ⟨q, ℓ, d, x, ret⟩) : P₀ ⊢ isTask r (envelope G q ℓ) ℓ d.f d.a d.B := by
  refine BIBase.Entails.trans ?_ (exists_intro (Ψ := fun ℓt => iprop(⌜ℓt < ℓ⌝ ∗
    ∃ μ : Measure, floor r (taskAt (envelope G q ℓ) ℓt μ d.f d.a d.B))) d.ℓt)
  refine BIBase.Entails.trans ?_ (sep_mono_right (exists_intro d.μ))
  refine BIBase.Entails.trans (emp_sep.2) (sep_mono (pure_intro hℓ) (floor_intro hP₀ ?_))
  unfold taskAt
  iintro HP %i %H %p %T %C HR
  ihave HG := hG ⟨H, p, T, C⟩ $$ HP
  dsimp only [envelope, runRes, retRes]
  iexists ⟨q, ℓ, d, ⟨H, p, T, C⟩, ret⟩
  iframe HG HR
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl⟩
  iintro %v ⟨-, Hv⟩
  iexact Hv

omit [TicketLockG GF] [QueueG GF] in
/-- **Submission** into the family of the queue's tasks. -/
theorem isTask_taskFamily (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) (d : TaskData)
    (ret : Val → Prop) {P₀ : IProp GF} (hP₀ : Fits r P₀) (hℓ : d.ℓt < ℓ)
    (hG : ∀ x, P₀ ⊢ G ⟨q, ℓ, d, x, ret⟩) : P₀ ⊢ isTask r (taskFamily G q ℓ) ℓ d.f d.a d.B :=
  (isTask_envelope r G q ℓ d ret hP₀ hℓ hG).trans
    (Task.isTask_mono r (envelope_le_taskFamily G q ℓ) ℓ d.f d.a d.B)

omit [TicketLockG GF] [QueueG GF] in
/-- An ordinary floored task is a task of the family. -/
theorem isTask_lwpFamily (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) (f a : Val)
    (B : OblIds) : isTask r lwpFamily ℓ f a B ⊢ isTask r (taskFamily G q ℓ) ℓ f a B :=
  Task.isTask_mono r (lwpFamily_le_taskFamily G q ℓ) ℓ f a B

end Lemmas

end LantanaTest.HeapLang.QueueClaims
