/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Queue.Invariant
public import Lantana.HeapLang.Lib.TicketLock.Guarantee

/-! # The queue: guarantees and runs

The queue guarantees what its lock does (`aliveFairLockTrSpec`): its invariant is ghost state and
fuel, the lock's resource is not seen by the lock's guarantee, and the discarded alive token keeps
the lock from being deleted. The guarantees are instances, so that a formula that holds a queue
infers them, and are proved by the rules, since the property leaves out the conjuncts of the
handle other than the lock. On the runs, every `enqueue` or `dequeue` that takes the lock
eventually releases it.

## Main statements
`queueTrSpec`, `guar_isQueue`, `guar_isQueueInit`, `release_progress` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Queue
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (TicketInfo IntMap isFairLockAlive aliveFairLockTrSpec vLock
  releaseProgress)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The guarantee of a queue: that of its lock, which cannot be deleted. -/
def queueTrSpec (ql : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (lhptr : Loc) (ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ₜ ∧ₜ
    aliveFairLockTrSpec tl

/-! ## The guarantees

The lock's guarantee holds from the level `2`, and so do the queue's. -/

section Guarantee
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The guarantee of the handle as an instance, for the guarantees of the formulas that hold a
queue. -/
instance guarOfAt_isQueue (G : S.Know) (ql : Val) (γ : QueueName) (ℓ : Layer)
    (φ : Val → OblIds → S.Code) {t : Ordinal.{0}} [RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isQueue ql γ ℓ φ) (queueTrSpec ql) := ⟨by
  unfold isQueue queueTrSpec
  iapply guarAt_exists
  iintro %lhptr
  iapply guarAt_exists
  iintro %ltptr
  iapply guarAt_exists
  iintro %tl
  iapply guarAt_sep
  · iapply guarAt_pure
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply GuarOfAt.guar_of⟩

/-- The guarantee of the handle. -/
theorem guar_isQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → S.Code) :
    ⊢ isQueue ql γ ℓ φ ⊨ₜ[2] queueTrSpec ql :=
  GuarOfAt.guar_of

/-- The guarantee of a queue whose invariant is not installed yet, as an instance. -/
instance guarOfAt_isQueueInit (G : S.Know) (ql : Val) (γ : QueueName)
    (φ : Val → OblIds → S.Code) {t : Ordinal.{0}} [RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isQueueInit ql γ φ) (queueTrSpec ql) := ⟨by
  unfold isQueueInit queueTrSpec
  iapply guarAt_exists
  iintro %lhptr
  iapply guarAt_exists
  iintro %ltptr
  iapply guarAt_exists
  iintro %tl
  iapply guarAt_sep
  · iapply guarAt_pure
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply GuarOfAt.guar_of⟩

/-- The guarantee of a queue whose invariant is not installed yet. -/
theorem guar_isQueueInit (ql : Val) (γ : QueueName) (φ : Val → OblIds → S.Code) :
    ⊢ isQueueInit ql γ φ ⊨ₜ[2] queueTrSpec ql :=
  GuarOfAt.guar_of

end Guarantee

/-! ## The runs -/

/-- The queue's lock makes release progress (`releaseProgress`): every `enqueue` or `dequeue`
that takes the lock eventually releases it. -/
theorem release_progress (ql : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : queueTrSpec ql τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = vQueue lhptr ltptr (vLock next curr) ∧ releaseProgress next curr τ := by
  obtain ⟨lhptr, ltptr, tl, rfl, htl⟩ := h
  obtain ⟨next, curr, rfl, hrp⟩ := TicketLock.aliveFairLock_releaseProgress tl τ htl
  exact ⟨lhptr, ltptr, next, curr, rfl, hrp⟩

end Lantana.HeapLang.Queue

end
