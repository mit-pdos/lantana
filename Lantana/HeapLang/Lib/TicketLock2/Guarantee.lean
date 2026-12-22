/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock.Guarantee
public import Lantana.HeapLang.Lib.TicketLock2.Invariant

/-! # The starvation-free ticket lock: guarantees and runs

The guarantees of the lock keep the trace content of its invariant (`next`, `curr`, the pure
facts and the pending tickets' finallys, which say that `curr` will reach them) and drop the ghost
state, the obligations and the protected resource. On the runs, the lock is starvation free:
whenever `next ↦ n` and `curr ↦ c`, each ticket `t` with `c < t ≤ n` is eventually served
(`fairLock_starvationFree`, with the property `starvationFree` of
`Lantana/HeapLang/Lib/TicketLock/Guarantee.lean`), and the holder of a token eventually releases
the lock (`lockToken_releases`).

## Main statements
`guar_lockInv`, `guar_isFairLock`, `guar_lockToken`, `lockInvTrSpec_starvationFree`,
`fairLock_starvationFree`, `lockToken_releases`, `isFairLock_starvationFree` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock2
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (IntMap starvationFree vLock)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The trace properties -/

/-- What a ticket guarantees: if it is pending, `curr` will reach it. -/
def ticketEntryTrSpec (curr : Loc) (c n t : Int) : TrProp (EventCfg Exp State Empty) :=
  (⌜True⌝ₜ ∧ₜ ⌜True⌝ₜ ∧ₜ ⌜True⌝ₜ) ∧ₜ
    ((⌜0 ≤ t ∧ t ≤ c⌝ₜ ∧ₜ ⌜True⌝ₜ) ∨ₜ
      (⌜c + 1 ≤ t ∧ t ≤ n⌝ₜ ∧ₜ ◇ₜ (pointsToTr curr hl_val(#t) (.own (Qp.half 1)) ∧ₜ ⌜True⌝ₜ)))

/-- What an acknowledgement guarantees: the ranges of its cases. -/
def ackEntryTrSpec (c n t : Int) : TrProp (EventCfg Exp State Empty) :=
  (⌜0 ≤ t ∧ t ≤ c⌝ₜ ∧ₜ ⌜True⌝ₜ) ∨ₜ ⌜t = c + 1⌝ₜ ∨ₜ (⌜c + 1 < t ∧ t ≤ n⌝ₜ ∧ₜ ⌜True⌝ₜ)

/-- The guarantee of the lock invariant. -/
def lockInvTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (n : Int) (c : Int) (tickets : IntMap OblId) (acks : IntMap Bool),
    pointsToTr next hl_val(#n) ∧ₜ pointsToTr curr hl_val(#c) (.own (Qp.half 1)) ∧ₜ ⌜True⌝ₜ ∧ₜ
    ⌜True⌝ₜ ∧ₜ
    ⌜(∀ t, (get? tickets t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧
      (∀ t, (get? acks t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧ 0 ≤ c ∧ c ≤ n⌝ₜ ∧ₜ
    (∀ₜ (t : Int) (κ : OblId), ⌜get? tickets t = some κ⌝ₜ →ₜ ticketEntryTrSpec curr c n t) ∧ₜ
    (∀ₜ (t : Int) (a : Bool), ⌜get? acks t = some a⌝ₜ →ₜ ackEntryTrSpec c n t) ∧ₜ
    ((⌜c = n⌝ₜ ∧ₜ pointsToTr curr hl_val(#c) (.own (Qp.half 1)) ∧ₜ ⌜True⌝ₜ) ∨ₜ
      (⌜c < n⌝ₜ ∧ₜ ((⌜True⌝ₜ ∧ₜ pointsToTr curr hl_val(#c) (.own (Qp.half 1)) ∧ₜ ⌜True⌝ₜ) ∨ₜ
        ⌜True⌝ₜ)))

/-- The guarantee of `isFairLock`: always, the guarantee of the lock invariant. -/
def fairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvTrSpec next curr

/-- The guarantee of a lock token: `curr` is at the ticket served, and will reach the next. -/
def lockTokenTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc) (u : Int), ⌜tl = vLock next curr⌝ₜ ∧ₜ
    pointsToTr curr hl_val(#u) (.own (Qp.half 1)) ∧ₜ ⌜True⌝ₜ ∧ₜ
    ◇ₜ (pointsToTr curr hl_val(#(u + 1)) (.own (Qp.half 1)) ∧ₜ ⌜True⌝ₜ)

/-! ## The guarantees

The finallys of the tickets and of the token are at the level `0`, the content of the invariant
is read at the level `1` of its always, and the handles at the level `2`. The protected resource
is checked against `⌜True⌝ₜ`. -/

section Guarantee
variable {S : Sig}

/-- The guarantee of a ticket as an instance, for the guarantee of the invariant. -/
instance guarOfAt_ticketEntry [GhostMapIn Int OblId IntMap S.Base]
    [Component (GenMap LockLevelR) S.Base] (G : S.Know) (γt γc : GName) (curr : Loc)
    (R : S.Code) (c n t : Int) (κ : OblId) {s : Ordinal.{0}} [RankLe (Rank.succ 0) s] :
    GuarOfAt S.bound (S.level.dec G) s (ticketEntry γt γc curr R c n t κ)
      (ticketEntryTrSpec curr c n t) := ⟨by
  unfold ticketEntry ticketEntryTrSpec
  exact IntoGuarAt.into_guar⟩

/-- The guarantee of an acknowledgement as an instance. -/
instance guarOfAt_ackEntry [GhostMapIn Int Bool IntMap S.Base] (G : S.Know) (γa : GName)
    (c n t : Int) {s : Ordinal.{0}} :
    GuarOfAt S.bound (S.level.dec G) s (ackEntry (S := S) γa c n t) (ackEntryTrSpec c n t) := ⟨by
  unfold ackEntry ackEntryTrSpec
  exact IntoGuarAt.into_guar⟩

/-- The guarantee of the content of the invariant, at the level of its always. -/
theorem guar_lockInv [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
    [Component (GenMap LockLevelR) S.Base] (G : S.Know) (γt γa γc : GName) (next curr : Loc)
    (R : S.Code) :
    ∀ {Q : S.Know → S.iProp} [(lockInv γt γa γc next curr R).Means Q],
      ⊢ Q G ⊨ₜ[1][G] lockInvTrSpec next curr := by
  have h' : (lockInv γt γa γc next curr R).Means _ := inferInstance
  intro Q h
  obtain rfl := h.pred_eq.symm.trans h'.pred_eq
  unfold lockInvTrSpec
  exact IntoGuarAt.into_guar

variable [GhostMapIn Int OblId IntMap S.Base]

/-- The guarantee of a lock token as an instance. -/
instance guarOfAt_lockToken (G : S.Know) (tl : Val) (γ : TicketLockName) (κu : OblId)
    (R : S.Code) {s : Ordinal.{0}} [RankLe (Rank.succ 0) s] :
    GuarOfAt S.bound (S.level.dec G) s (lockToken tl γ κu R) (lockTokenTrSpec tl) := ⟨by
  unfold lockToken lockTokenTrSpec
  exact IntoGuarAt.into_guar⟩

/-- The guarantee of a lock token. -/
theorem guar_lockToken (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) :
    ⊢ lockToken tl γ κu R ⊨ₜ[1] lockTokenTrSpec tl :=
  GuarOfAt.guar_of

variable [GhostMapIn Int Bool IntMap S.Base] [Component (GenMap LockLevelR) S.Base]

/-- The guarantee of the handle as an instance, for the guarantees of the formulas that hold a
lock. -/
instance guarOfAt_isFairLock (G : S.Know) (tl : Val) (γ : TicketLockName) (R : S.Code)
    {s : Ordinal.{0}} [hst : RankLe (Rank.succ 1) s] :
    GuarOfAt S.bound (S.level.dec G) s (isFairLock tl γ R) (fairLockTrSpec tl) := ⟨by
  have h1s : (1 : Ordinal.{0}) < s := Rank.succ_le_iff.mp hst.le
  unfold isFairLock fairLockTrSpec
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guarAt_sep
  · iapply guarAt_pure
  iapply Level.guar_alwaysI_valid h1s fun G' => guar_lockInv G' γ.γt γ.γa γ.γc next curr R⟩

/-- The guarantee of the handle. -/
theorem guar_isFairLock (tl : Val) (γ : TicketLockName) (R : S.Code) :
    ⊢ isFairLock tl γ R ⊨ₜ[2] fairLockTrSpec tl :=
  GuarOfAt.guar_of

end Guarantee

/-! ## The runs -/

/-- From the guarantee of the invariant: the atoms fix `n` and `c`, the pure facts give the
ticket `t` its obligation, whose branch for pending tickets is the finally. -/
theorem lockInvTrSpec_starvationFree (next curr : Loc) :
    (□ₜ lockInvTrSpec next curr) ⊆ starvationFree next curr := by
  intro τ h m hm n c t hn hc ht
  obtain ⟨n', c', tickets, acks, hn', hc', -, -, hpure, htk, -⟩ := h m hm
  have ht : c < t ∧ t ≤ n := ht
  have hpure : (∀ t, (get? tickets t).isSome ↔ 0 ≤ t ∧ t ≤ n') ∧
      (∀ t, (get? acks t).isSome ↔ 0 ≤ t ∧ t ≤ n') ∧ 0 ≤ c' ∧ c' ≤ n' := hpure
  obtain rfl : n' = n := by
    simpa using pointsToTr_agree (dq₁ := .own 1) (dq₂ := .own 1) hn' hn
  obtain rfl : c' = c := by
    simpa using pointsToTr_agree (dq₁ := .own (Qp.half 1)) (dq₂ := .own 1) hc' hc
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp ((hpure.1 t).mpr ⟨by omega, ht.2⟩)
  rcases (htk t κ hκ).2 with ⟨ht', -⟩ | ⟨-, m', hm', ⟨hfin, -⟩, -⟩
  · have ht' : 0 ≤ t ∧ t ≤ c' := ht'
    exact absurd ht'.2 (by omega)
  · exact ⟨m', hm', hfin, fun _ _ _ => trivial⟩

/-- Starvation freedom of the cells of the lock `tl`. -/
def fairLockStarvationFree (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ starvationFree next curr

/-- A lock is starvation free. -/
theorem fairLock_starvationFree (tl : Val) :
    fairLockTrSpec tl ⊆ fairLockStarvationFree tl := by
  rintro τ ⟨next, curr, htl, h⟩
  exact ⟨next, curr, htl, lockInvTrSpec_starvationFree next curr τ h⟩

/-- The holder of a lock token, serving the ticket `u`, eventually releases the lock. -/
def lockTokenTr (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc) (u : Int), ⌜tl = vLock next curr⌝ₜ ∧ₜ
    pointsToTr curr hl_val(#u) ∧ₜ ◇ₜ pointsToTr curr hl_val(#(u + 1))

/-- The holder of a token releases the lock. -/
theorem lockToken_releases (tl : Val) : lockTokenTrSpec tl ⊆ lockTokenTr tl := by
  rintro τ ⟨next, curr, u, htl, hu, -, m, hm, ⟨hfin, -⟩, -⟩
  exact ⟨next, curr, u, htl, hu, m, hm, hfin, fun _ _ _ => trivial⟩

/-- The guarantee of the handle, weakened to starvation freedom. -/
theorem isFairLock_starvationFree {S : Sig} [GhostMapIn Int OblId IntMap S.Base]
    [GhostMapIn Int Bool IntMap S.Base] [Component (GenMap LockLevelR) S.Base] (tl : Val)
    (γ : TicketLockName) (R : S.Code) :
    ⊢ isFairLock tl γ R ⊨ₜ[2] fairLockStarvationFree tl :=
  (guar_isFairLock tl γ R).trans (guarAt_weaken (fairLock_starvationFree tl))

end Lantana.HeapLang.TicketLock2

end
