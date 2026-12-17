/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueue

/-! # The task queue over an envelope of stored claims

The tasks of a queue keyed by `QueueKey`: the family of a queue is the plain judgment or the
envelope of the claims held at a predicate of keys, and `isClaimQueue` is the queue's handle at
that family. The family runs with the handle when the claims run as plain `lWP`s, and a capture
that fits at the rank of tasks and entails the claim of a task for every run of the worker is a
task of the family. Nothing here is on the side of knowledge: the predicate is any predicate of
keys; `QueueClaims.lean` takes it to be what is known of the claims of tasks.
See `docs/program-logic.md`, §2.6. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.QueueEnvelope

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
  /-- The function called. -/
  f : Val
  /-- The argument. -/
  a : Val
  /-- The obligations the task discharges. -/
  B : OblIds
  /-- The layer of the fuel the task is run with. -/
  ℓt : Layer
  /-- The measure of the fuel the task is run with. -/
  μ : Measure

/-- What the worker chooses when it runs a task: the bill `H` of its thread, the parent `p`, the
children `T` of the parent and the evaluation context `ctx`. -/
structure RunData where
  /-- The bill of the worker's thread. -/
  H : OblIds
  /-- The parent of the task's obligations. -/
  p : Parent
  /-- The children of the parent. -/
  T : OblIds
  /-- The evaluation context of the call. -/
  ctx : List ECtxItem

/-- A claim about a task of the queue `q` at layer `ℓ`, for one run of the worker, whose result
satisfies `ret`. -/
structure QueueKey where
  /-- The queue. -/
  q : Val
  /-- The layer of the queue. -/
  ℓ : Layer
  /-- The task. -/
  d : TaskData
  /-- The worker's choices for the run. -/
  x : RunData
  /-- What the result satisfies. -/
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
(`isTask_lwpFamily`). -/
theorem lwpFamily_le_taskFamily (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) :
    lwpFamily ≤ taskFamily G q ℓ :=
  Lattice.pi_le_iff_entails.2 fun _ => or_intro_l

variable [TicketLockG GF] [QueueG GF] (r : GF.I)

/-- The handle of a queue whose tasks are in the family of `G`. -/
abbrev isClaimQueue (G : QueueKey → IProp GF) (q : Val) (γ : QueueName) (ℓ : Layer) :
    IProp GF :=
  isTaskQueueOf r (taskFamily G q ℓ) q γ ℓ

end Envelope

/-! ## Execution and submission -/

section Lemmas
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
  [TicketLockG GF] [QueueG GF] (r : GF.I)

/-- Execution from body proofs: if every claim of `G` runs as a plain `lWP` from the handle of its
queue and what the worker gives it, the family of `G` runs. -/
theorem runs_of_lwp (G : QueueKey → IProp GF)
    (h : ∀ (c : QueueKey) (γ : QueueName) (i : ThreadId),
      G c ∗ isClaimQueue r G c.q γ c.ℓ ∗ runRes c i ⊢ lWP c.expr @ i {{ retRes c i }})
    (q : Val) (γ : QueueName) (ℓ : Layer) : Runs r (taskFamily G q ℓ) q γ ℓ := by
  intro i E e Φ
  dsimp only [taskFamily, lwpFamily, envelope]
  iintro ⟨#IQ, H | ⟨%c, %hc, HG, HR, HΦ⟩⟩
  · iexact H
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
  iapply lwp_wand $$ [HG HR] HΦ
  iapply h c γ i
  iframe HG HR IQ

/-- Linking two providers: if the claims of each of `G₁` and `G₂` run as a plain `lWP` at every
knowledge that holds both, the family of their sum runs. -/
theorem runs_or (G₁ G₂ : QueueKey → IProp GF)
    (h₁ : ∀ G : QueueKey → IProp GF, (∀ c, G₁ c ⊢ G c) → (∀ c, G₂ c ⊢ G c) →
      ∀ (c : QueueKey) (γ : QueueName) (i : ThreadId),
        G₁ c ∗ isClaimQueue r G c.q γ c.ℓ ∗ runRes c i ⊢ lWP c.expr @ i {{ retRes c i }})
    (h₂ : ∀ G : QueueKey → IProp GF, (∀ c, G₁ c ⊢ G c) → (∀ c, G₂ c ⊢ G c) →
      ∀ (c : QueueKey) (γ : QueueName) (i : ThreadId),
        G₂ c ∗ isClaimQueue r G c.q γ c.ℓ ∗ runRes c i ⊢ lWP c.expr @ i {{ retRes c i }})
    (q : Val) (γ : QueueName) (ℓ : Layer) :
    Runs r (taskFamily (fun c => iprop(G₁ c ∨ G₂ c)) q ℓ) q γ ℓ := by
  refine runs_of_lwp r _ (fun c γ i => ?_) q γ ℓ
  iintro ⟨H | H, #IQ, HR⟩
  · iapply h₁ _ (fun _ => or_intro_l) (fun _ => or_intro_r) c γ i
    iframe H IQ HR
  · iapply h₂ _ (fun _ => or_intro_l) (fun _ => or_intro_r) c γ i
    iframe H IQ HR

omit [InvGS GF] [FairChoices Idx] [TicketLockG GF] [QueueG GF] in
/-- Submission: a capture that fits at `r` and entails the claim of the task `d` for every run of
the worker is a task of the envelope of `G`, for every knowledge `G`. -/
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
theorem isTask_taskFamily (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) (d : TaskData)
    (ret : Val → Prop) {P₀ : IProp GF} (hP₀ : Fits r P₀) (hℓ : d.ℓt < ℓ)
    (hG : ∀ x, P₀ ⊢ G ⟨q, ℓ, d, x, ret⟩) : P₀ ⊢ isTask r (taskFamily G q ℓ) ℓ d.f d.a d.B :=
  (isTask_envelope r G q ℓ d ret hP₀ hℓ hG).trans
    (Task.isTask_mono r (envelope_le_taskFamily G q ℓ) ℓ d.f d.a d.B)

omit [TicketLockG GF] [QueueG GF] in
theorem isTask_lwpFamily (G : QueueKey → IProp GF) (q : Val) (ℓ : Layer) (f a : Val)
    (B : OblIds) : isTask r lwpFamily ℓ f a B ⊢ isTask r (taskFamily G q ℓ) ℓ f a B :=
  Task.isTask_mono r (lwpFamily_le_taskFamily G q ℓ) ℓ f a B

end Lemmas

end Lantana.HeapLang.Examples.QueueEnvelope
