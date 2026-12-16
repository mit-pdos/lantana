/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Queue.Defs

/-! # The queue: guarantees and traces

`guar_isQueue` and `guar_isQueueInit`: the queue guarantees what its lock does
(`aliveFairLockTrSpec`), its own invariants being ghost state. At the level of traces,
`release_progress`: every `enqueue` or `dequeue` that takes the lock eventually releases it.

See `Lantana/HeapLang/Examples/TicketLock/Guarantee.lean` for the lock's guarantee.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Queue

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (TicketLockG TicketLockName isFairLock isFairLockAlive
  lockToken aliveFairLockTrSpec ownAlive ownLayer vLock releaseProgress)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## Temporal guarantees

The queue guarantees what its lock does: `queueInv` is ghost state, `queueLock` is the lock's
resource (whose guarantee the lock does not export), and `γ ↪LOCK_AL{.discard}` keeps the lock
from being deleted (`guar_isFairLockAlive`). -/

section Guarantee

/-- The guarantee of a queue: that of its alive lock. -/
def queueTrSpec (ql : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (lhptr : Loc) (ltptr : Loc) (tl : Val), ⌜ql = vQueue lhptr ltptr tl⌝ₜ ∧ₜ
    aliveFairLockTrSpec tl

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF]
  [QueueG GF] [FairChoices Idx]

theorem guar_isQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF)
    {s : GF.I} [∀ v B, HasRank (φ v B) s] :
    ⊢@{IProp GF} isQueue ql γ ℓ φ ⊨ₜ queueTrSpec ql := by
  unfold isQueue queueTrSpec
  iapply guarAt_exists
  iintro %lhptr
  iapply guarAt_exists
  iintro %ltptr
  iapply guarAt_exists
  iintro %tl
  iapply guar_and (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_pure
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_isFairLockAlive

/-- Clients see the queue's guarantee, not its invariant. -/
instance intoGuarAt_isQueue (ql : Val) (γ : QueueName) (ℓ : Layer) (φ : Val → OblIds → IProp GF)
    {s : GF.I} [∀ v B, HasRank (φ v B) s] {t : GF.I} [RankLe (Rank.succ (Rank.succ s)) t] :
    IntoGuarAt t (isQueue ql γ ℓ φ) (queueTrSpec ql) :=
  .mono_rank (r := Rank.succ (Rank.succ s)) ⟨guar_isQueue ql γ ℓ φ⟩

theorem guar_isQueueInit (ql : Val) (γ : QueueName) (φ : Val → OblIds → IProp GF) {s : GF.I}
    [∀ v B, HasRank (φ v B) s] :
    ⊢@{IProp GF} isQueueInit ql γ φ ⊨ₜ queueTrSpec ql := by
  unfold isQueueInit queueTrSpec
  iapply guarAt_exists
  iintro %lhptr
  iapply guarAt_exists
  iintro %ltptr
  iapply guarAt_exists
  iintro %tl
  iapply guar_and (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_pure
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_isFairLockAlive

end Guarantee

/-! ## Progress of the queue's lock, at the level of traces -/

/-- The queue's lock makes release progress (`releaseProgress`): every `enqueue` or `dequeue`
that takes the lock eventually releases it. -/
theorem release_progress (ql : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : queueTrSpec ql τ) :
    ∃ lhptr ltptr next curr : Loc,
      ql = vQueue lhptr ltptr (vLock next curr) ∧ releaseProgress next curr τ := by
  obtain ⟨lhptr, ltptr, tl, rfl, htl⟩ := h
  obtain ⟨next, curr, rfl, hrp⟩ := TicketLock.aliveFairLock_releaseProgress tl τ htl
  exact ⟨lhptr, ltptr, next, curr, rfl, hrp⟩

end Lantana.HeapLang.Examples.Queue
