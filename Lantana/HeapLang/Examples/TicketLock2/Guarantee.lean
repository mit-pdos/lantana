/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2.Invariant

/-! # The starvation-free ticket lock: guarantees and traces

The guarantees are inferred at every rank above that of the definition (`GuarOfAt`):
`lockInvTrSpec`, `fairLockTrSpec` and `lockTokenTrSpec`. At the level of traces, `starvationFree`:
whenever `next ↦ n` and `curr ↦ c`, each ticket `t` with `c < t ≤ n` is eventually served
(`fairLock_starvationFree`). The last section states starvation freedom as a guarantee.

See `Lantana/HeapLang/Examples/TicketLock2Client.lean` for an end-to-end theorem.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Iris.Std (get? insert delete)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## Temporal guarantees

The guarantees are inferred at every rank above that of the definition (`GuarOfAt`): `⌜True⌝ₜ`
for the ghost state, `R` and the obligations; the pending tickets `c + 1 ≤ t ≤ n` carry
`◇ (curr ↦ t)`. -/

section Guarantee

/-- What a ticket guarantees. -/
def ticketEntryTrSpec (curr : Loc) (c n t : Int) : TrProp (EventCfg Exp State Empty) :=
  (⌜True⌝ₜ ∧ₜ ⌜True⌝ₜ ∧ₜ ⌜True⌝ₜ) ∧ₜ
    ((⌜0 ≤ t ∧ t ≤ c⌝ₜ ∧ₜ ⌜True⌝ₜ) ∨ₜ
      (⌜c + 1 ≤ t ∧ t ≤ n⌝ₜ ∧ₜ
        ◇ₜ (TrProp.state (PointsToSat curr half (vInt t)) ∧ₜ ⌜True⌝ₜ)))

/-- What an acknowledgement guarantees. -/
def ackEntryTrSpec (c n t : Int) : TrProp (EventCfg Exp State Empty) :=
  (⌜0 ≤ t ∧ t ≤ c⌝ₜ ∧ₜ ⌜True⌝ₜ) ∨ₜ ⌜t = c + 1⌝ₜ ∨ₜ (⌜c + 1 < t ∧ t ≤ n⌝ₜ ∧ₜ ⌜True⌝ₜ)

/-- The guarantee of the invariant, as inferred. -/
def lockInvTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (n : Int) (c : Int) (tickets : IntMap OblId) (acks : IntMap Bool),
    TrProp.state (PointsToSat next (.own 1) (vInt n)) ∧ₜ
    TrProp.state (PointsToSat curr half (vInt c)) ∧ₜ (⌜True⌝ₜ ∧ₜ ⌜True⌝ₜ) ∧ₜ
    ⌜∀ t, (get? tickets t).isSome ↔ (get? acks t).isSome⌝ₜ ∧ₜ ⌜0 ≤ c ∧ c ≤ n⌝ₜ ∧ₜ
    ⌜∀ t, (get? tickets t).isSome ↔ (0 ≤ t ∧ t ≤ n)⌝ₜ ∧ₜ
    (∀ₜ (t : Int) (κ : OblId), ⌜get? tickets t = some κ⌝ₜ →ₜ ticketEntryTrSpec curr c n t) ∧ₜ
    (∀ₜ (t : Int) (a : Bool), ⌜get? acks t = some a⌝ₜ →ₜ ackEntryTrSpec c n t) ∧ₜ
    ((⌜c = n⌝ₜ ∧ₜ (TrProp.state (PointsToSat curr half (vInt c)) ∧ₜ ⌜True⌝ₜ)) ∨ₜ
      (⌜c < n⌝ₜ ∧ₜ ((⌜True⌝ₜ ∧ₜ TrProp.state (PointsToSat curr half (vInt c)) ∧ₜ
        ⌜True⌝ₜ) ∨ₜ ⌜True⌝ₜ)))

def fairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc), ⌜tl = hl_val((#next, #curr))⌝ₜ ∧ₜ □ₜ lockInvTrSpec next curr

/-- The guarantee of a lock token: the holder releases the lock. -/
def lockTokenTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc) (u : Int), ⌜tl = hl_val((#next, #curr))⌝ₜ ∧ₜ
    (TrProp.state (PointsToSat curr half (vInt u)) ∧ₜ ⌜True⌝ₜ ∧ₜ
      ◇ₜ (TrProp.state (PointsToSat curr half (vInt (u + 1))) ∧ₜ ⌜True⌝ₜ))

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx]

instance guarOfAt_ticketEntry (γt γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] (c n t : Int) (κ : OblId) {s : GF.I} [RankLe (Rank.succ r) s] :
    GuarOfAt s (ticketEntry γt γc curr R c n t κ) (ticketEntryTrSpec curr c n t) := by
  unfold ticketEntry ticketEntryTrSpec; infer_instance

instance guarOfAt_ackEntry (γa : GName) (c n t : Int) {s : GF.I} :
    GuarOfAt s (ackEntry (GF := GF) γa c n t) (ackEntryTrSpec c n t) := by
  unfold ackEntry ackEntryTrSpec; infer_instance

instance guarOfAt_lockInv (γt γa γc : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] {s : GF.I} [RankLe (Rank.succ r) s] :
    GuarOfAt s (lockInv γt γa γc next curr R) (lockInvTrSpec next curr) := by
  unfold lockInv lockInvTrSpec; infer_instance

/-- Clients see the lock's guarantee, not its invariant. -/
instance guarOfAt_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    GuarOfAt s (isFairLock tl γ R) (fairLockTrSpec tl) := by
  unfold isFairLock fairLockTrSpec; infer_instance

theorem guar_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : ⊢@{IProp GF} isFairLock tl γ R ⊨ₜ fairLockTrSpec tl :=
  GuarOfAt.guar_of

instance guarOfAt_lockToken (tl : Val) (γ : TicketLockName) (κu : OblId) (R : IProp GF)
    {r : GF.I} [HasRank R r] {s : GF.I} [RankLe (Rank.succ r) s] :
    GuarOfAt s (lockToken tl γ κu R) (lockTokenTrSpec tl) := by
  unfold lockToken lockTokenTrSpec; infer_instance

theorem guar_lockToken (tl : Val) (γ : TicketLockName) (κu : OblId) (R : IProp GF) {r : GF.I}
    [HasRank R r] : ⊢@{IProp GF} lockToken tl γ κu R ⊨ₜ lockTokenTrSpec tl :=
  GuarOfAt.guar_of

end Guarantee

/-! ## Starvation freedom, at the level of traces -/

section Traces

/-- `l ↦ v` in the current state of the trace. -/
abbrev trPointsTo (l : Loc) (v : Val) : TrProp (EventCfg Exp State Empty) :=
  TrProp.state (PointsToSat l (.own 1) v)

/-- Starvation freedom of the ticket lock `(next, curr)`: whenever
`next ↦ n` and `curr ↦ c`, every ticket `t` with `c < t ≤ n` is eventually served. -/
def starvationFree (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (∀ₜ (n : Int) (c : Int) (t : Int), trPointsTo next (vInt n) →ₜ
    trPointsTo curr (vInt c) →ₜ ⌜c < t ∧ t ≤ n⌝ₜ →ₜ ◇ₜ trPointsTo curr (vInt t))

/-- Two readings of one location agree. -/
theorem pointsToSat_agree {l : Loc} {dq₁ dq₂ : DFrac} {v₁ v₂ : Val} {σ : State}
    {tp : List Exp} (h₁ : PointsToSat l dq₁ v₁ σ tp) (h₂ : PointsToSat l dq₂ v₂ σ tp) :
    v₁ = v₂ := by
  simp only [PointsToSat] at h₁ h₂
  rw [h₁] at h₂
  simpa using h₂

/-- From the invariant's reading: the atoms fix `n` and `c`, the pure facts give the ticket `t`
its obligation, whose branch for pending tickets is the finally. -/
theorem lockInvTrSpec_starvationFree (next curr : Loc) :
    (□ₜ lockInvTrSpec next curr) ⊆ starvationFree next curr := by
  intro τ h m hm n c t hn hc ht
  obtain ⟨n', c', tickets, acks, hn', hc', -, -, hb, hdomt, htk, -⟩ := h m hm
  have ht : c < t ∧ t ≤ n := ht
  have hb : 0 ≤ c' ∧ c' ≤ n' := hb
  have hdomt : ∀ t, (get? tickets t).isSome ↔ (0 ≤ t ∧ t ≤ n') := hdomt
  obtain rfl : n' = n := by
    simpa [vInt] using
      pointsToSat_agree (dq₁ := .own 1) (dq₂ := .own 1) (tp := (τ.seq m).cfg.1) hn' hn
  obtain rfl : c' = c := by
    simpa [vInt] using
      pointsToSat_agree (dq₁ := half) (dq₂ := .own 1) (tp := (τ.seq m).cfg.1) hc' hc
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp ((hdomt t).mpr ⟨by omega, ht.2⟩)
  rcases (htk t κ hκ).2 with ⟨ht', -⟩ | ⟨-, m', hm', ⟨hfin, -⟩, -⟩
  · have ht' : 0 ≤ t ∧ t ≤ c' := ht'
    exact absurd ht'.2 (by omega)
  · exact ⟨m', hm', hfin, fun _ _ _ => trivial⟩

/-- The trace property of a fair lock: starvation freedom of its two cells. -/
def fairLockStarvationFree (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc), ⌜tl = hl_val((#next, #curr))⌝ₜ ∧ₜ starvationFree next curr

theorem fairLock_starvationFree (tl : Val) :
    fairLockTrSpec tl ⊆ fairLockStarvationFree tl := by
  rintro τ ⟨next, curr, htl, h⟩
  exact ⟨next, curr, htl, lockInvTrSpec_starvationFree next curr τ h⟩

/-- The holder of a lock token (serving the ticket `u`) eventually releases the lock. -/
def lockTokenTr (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc) (u : Int), ⌜tl = hl_val((#next, #curr))⌝ₜ ∧ₜ
    trPointsTo curr (vInt u) ∧ₜ ◇ₜ trPointsTo curr (vInt (u + 1))

theorem lockToken_releases (tl : Val) : lockTokenTrSpec tl ⊆ lockTokenTr tl := by
  rintro τ ⟨next, curr, u, htl, hu, -, m, hm, ⟨hfin, -⟩, -⟩
  exact ⟨next, curr, u, htl, hu, m, hm, hfin, fun _ _ _ => trivial⟩

end Traces

/-! ## Starvation freedom as a guarantee -/

section CastGuarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx]

/-- The lock's guarantee, weakened to its trace property. -/
theorem isFairLock_starvationFree (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : ⊢@{IProp GF} isFairLock tl γ R ⊨ₜ fairLockStarvationFree tl :=
  (guar_isFairLock tl γ R).trans (guarAt_weaken (fairLock_starvationFree tl))

end CastGuarantee

end Lantana.HeapLang.Examples.TicketLock2
