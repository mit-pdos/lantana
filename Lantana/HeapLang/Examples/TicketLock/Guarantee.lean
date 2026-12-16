/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock.Invariant

/-! # The ticket lock: guarantees and traces

The guarantees `guar_isFairLock` and `guar_isFairLockAlive` (with `IntoGuarAt` instances) keep
the trace content of the invariants (`next`, `curr` and the holder's `finallyI`) and drop the
ghost conjuncts; `isFairLock_register_alive` registers the invariant of a lock that cannot be
deleted under its alive branch. At the level of traces a lock that cannot be deleted makes
release progress (`aliveFairLock_releaseProgress`), and with `next` monotone, which this
guarantee does not record, it is starvation free (`releaseProgress_starvationFree`).

See `Lantana/HeapLang/Examples/TicketLockMono.lean` for a guarantee that records it.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

/-! ## Temporal guarantees

The guarantees keep the trace content of the invariants: the values of `next` and `curr`, and
the `finallyI` of the unlock obligation of ticket `c + 1`. The ghost conjuncts are dropped, and
the guarantees are proved with the rules of `GuaranteeRules`. -/

section Guarantee

/-- `l ↦{q} v` as a trace property. -/
abbrev ptsSpec (l : Loc) (q : Qp) (v : Val) : TrProp (EventCfg Exp State Empty) :=
  TrProp.state (PointsToSat l (.own q) v)

/-- The holder will increment `curr`. -/
abbrev releasedTrSpec (curr : Loc) (c : Int) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ (ptsSpec curr q34 (vz (c + 1)) ∧ₜ ⌜True⌝ₜ)

/-- The holder part of the alive lock invariant: free, or ticket `c + 1` will be released. -/
def holderTrSpec (curr : Loc) (c n : Int) : TrProp (EventCfg Exp State Empty) :=
  (⌜c = n⌝ₜ ∧ₜ ptsSpec curr q34 (vz c) ∧ₜ ⌜True⌝ₜ) ∨ₜ (⌜c < n⌝ₜ ∧ₜ releasedTrSpec curr c)

/-- The guarantee of the alive branch of the lock invariant. -/
def lockInvAliveTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (n : Int) (c : Int), ptsSpec next 1 (vz n) ∧ₜ ptsSpec curr q14 (vz c) ∧ₜ
    ⌜0 ≤ c ∧ c ≤ n⌝ₜ ∧ₜ holderTrSpec curr c n

/-- The guarantee of the lock invariant: its left disjunct (a deleted lock) is ghost state. -/
def lockInvTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∨ₜ lockInvAliveTrSpec next curr

/-- The guarantee of the token's invariant: nobody holds the lock (ghost state), or its holder
will increment `curr`. -/
def lockTokenInvTrSpec (curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ c : Int, ⌜True⌝ₜ ∨ₜ (ptsSpec curr q34 (vz c) ∧ₜ releasedTrSpec curr c)

/-- The guarantee of `isFairLock`, vacuous on traces since the lock can be deleted; see
`guar_isFairLockAlive`. -/
def fairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvTrSpec next curr ∧ₜ
    □ₜ lockTokenInvTrSpec curr

/-- The guarantee of a lock that cannot be deleted. -/
def aliveFairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  fairLockTrSpec tl ∧ₜ
    ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvAliveTrSpec next curr

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF]
  [FairChoices Idx]

omit [TicketLockG GF] in
/-- Dropping the left resource of a separating conjunction. -/
theorem guar_sep_drop {P Q : IProp GF} {r t : GF.I} [HasRank Q r] [HasRank iprop(P ∗ Q) t]
    {G : TrProp (EventCfg Exp State Empty)} (hr : r ≤ t) (h : ⊢ Q ⊨ₜ G) :
    ⊢@{IProp GF} iprop(P ∗ Q) ⊨ₜ G := by
  refine h.trans ?_
  iintro #HG
  iapply guar_mono hr $$ [] HG
  imodintro
  iintro ⟨-, HQ⟩
  iexact HQ

omit [TicketLockG GF] in
/-- Dropping the right resource of a separating conjunction. -/
theorem guar_sep_drop_right {P Q : IProp GF} {r t : GF.I} [HasRank P r] [HasRank iprop(P ∗ Q) t]
    {G : TrProp (EventCfg Exp State Empty)} (hr : r ≤ t) (h : ⊢ P ⊨ₜ G) :
    ⊢@{IProp GF} iprop(P ∗ Q) ⊨ₜ G := by
  refine h.trans ?_
  iintro #HG
  iapply guar_mono hr $$ [] HG
  imodintro
  iintro ⟨HP, -⟩
  iexact HP

omit [TicketLockG GF] in
/-- A pure fact, read as a weaker one. -/
theorem guar_pure_weaken {φ ψ : Prop} (h : φ → ψ) :
    ⊢@{IProp GF} iprop(⌜φ⌝) ⊨ₜ (⌜ψ⌝ₜ : TrProp (EventCfg Exp State Empty)) :=
  (guarAt_pure φ).trans (guarAt_weaken (fun _ => h))

omit [TicketLockG GF] in
theorem guar_released (curr : Loc) (c : Int) (R : IProp GF) {r : GF.I} [HasRank R r] :
    ⊢@{IProp GF} released curr c R ⊨ₜ (ptsSpec curr q34 (vz (c + 1)) ∧ₜ ⌜True⌝ₜ) := by
  unfold released
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_stateFact
  · iapply guarAt_true

omit [TicketLockG GF] in
theorem guar_finally_released (κ : OblId) (q : Qp) (curr : Loc) (c : Int) (R : IProp GF)
    {r : GF.I} [HasRank R r] :
    ⊢@{IProp GF} finallyI eventuallyN κ q (released curr c R) ⊨ₜ releasedTrSpec curr c :=
  guarAt_finallyI_valid (Rank.lt_succ r) (guarAt_true (P := iprop(True))) (guar_released curr c R)

theorem guar_holderSt (γt γo γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r]
    (c n : Int) : ⊢@{IProp GF} holderSt γt γo γc curr R c n ⊨ₜ holderTrSpec curr c n := by
  unfold holderSt holderTrSpec
  -- The ascription unifies the rank instance of `holderSt`, which `iapply` does not unfold.
  iapply (guar_or (Rank.le_succ r) Rank.le_rfl : _ ⊢ _ -∗ holderSt γt γo γc curr R c n ⊨ₜ _)
  · iapply guar_sep (Rank.zero_le _) Rank.le_rfl
    · iapply guarAt_pure
    iapply guar_sep (Rank.zero_le _) Rank.le_rfl
    · iapply guarAt_stateFact
    · iapply guarAt_true
  · iapply guar_sep (Rank.zero_le _) Rank.le_rfl
    · iapply guarAt_pure
    iapply guarAt_exists_ghost
    iintro %ℓ
    iapply guarAt_exists_ghost
    iintro %κ
    iapply guar_sep_drop Rank.le_rfl
    iapply guar_sep_drop Rank.le_rfl
    iapply guar_sep_drop Rank.le_rfl
    iapply guar_sep_drop_right Rank.le_rfl
    iapply guar_finally_released

theorem guar_lockInvAlive (γt γo γc : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] :
    ⊢@{IProp GF} lockInvAlive .pointsTo γt γo γc next curr R ⊨ₜ lockInvAliveTrSpec next curr := by
  unfold lockInvAlive lockInvAliveTrSpec
  iapply guarAt_exists
  iintro %n
  iapply guarAt_exists
  iintro %c
  iapply guarAt_exists_ghost
  iintro %tickets
  iapply guarAt_exists_ghost
  iintro %obls
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_stateFact
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_stateFact
  iapply guar_sep_drop Rank.le_rfl
  iapply guar_sep_drop Rank.le_rfl
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guar_pure_weaken (by exact fun h => ⟨h.2.2.1, h.2.2.2⟩)
  iapply guar_sep_drop Rank.le_rfl
  iapply guar_holderSt

theorem guar_lockInv (γt γo γc γa : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] :
    ⊢@{IProp GF} lockInv .pointsTo γt γo γc γa next curr R ⊨ₜ lockInvTrSpec next curr := by
  unfold lockInv lockInvTrSpec
  iapply (guar_or (Rank.zero_le _) Rank.le_rfl :
    _ ⊢ _ -∗ lockInv .pointsTo γt γo γc γa next curr R ⊨ₜ _)
  · iapply guarAt_true
  · iapply guar_lockInvAlive

theorem guar_lockTokenInv (γo γk : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r] :
    ⊢@{IProp GF} lockTokenInv γo γk curr R ⊨ₜ lockTokenInvTrSpec curr := by
  unfold lockTokenInv lockTokenInvTrSpec
  iapply guarAt_exists
  iintro %c
  iapply guar_or (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_true
  iapply guarAt_exists_ghost
  iintro %κ
  iapply guar_sep_drop Rank.le_rfl
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_stateFact
  iapply guar_sep_drop Rank.le_rfl
  iapply guar_finally_released

theorem guar_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    ⊢@{IProp GF} isFairLock tl γ R ⊨ₜ fairLockTrSpec tl := by
  unfold isFairLock isFairLockWith fairLockTrSpec
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_pure
  iapply guar_sep Rank.le_rfl Rank.le_rfl
  · iapply guarAt_alwaysI_valid (Rank.lt_succ _) (guar_lockInv γ.γt γ.γo γ.γc γ.γa next curr R)
  · iapply guarAt_alwaysI_valid (Rank.lt_succ _) (guar_lockTokenInv γ.γo γ.γk curr R)

/-- Clients see the lock's guarantee, not its invariant. -/
instance intoGuarAt_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    IntoGuarAt s (isFairLock tl γ R) (fairLockTrSpec tl) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isFairLock tl γ R⟩

theorem guar_isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : ⊢@{IProp GF} isFairLockAlive tl γ R ⊨ₜ aliveFairLockTrSpec tl := by
  unfold isFairLockAlive isFairLockAliveWith aliveFairLockTrSpec
  iapply (guar_sep Rank.le_rfl Rank.le_rfl : _ ⊢ _ -∗ isFairLockAlive tl γ R ⊨ₜ _)
  · iapply (show ⊢@{IProp GF} isFairLockWith .pointsTo tl γ R ⊨ₜ _ from guar_isFairLock tl γ R)
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_pure
  · iapply guarAt_alwaysIAs_valid (Rank.lt_succ _) (guar_lockInvAlive γ.γt γ.γo γ.γc next curr R)

instance intoGuarAt_isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    IntoGuarAt s (isFairLockAlive tl γ R) (aliveFairLockTrSpec tl) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isFairLockAlive tl γ R⟩

/-- A persistent alive token (as the queue keeps) rules out deletion, hence the left disjunct
of `lockInv`: the lock invariant is registered under its alive branch. -/
theorem isFairLockWith_register_alive (X : NextCell GF) (E : CoPset) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (hE : ↑invN ⊆ E) :
    isFairLockWith X tl γ R ⊢ (γ ↪LOCK_AL{.discard}) -∗ |={E}=>m isFairLockAliveWith X tl γ R := by
  iintro #H #AL
  unfold isFairLockWith
  icases H with ⟨%next, %curr, %htl, #I, #K⟩
  imod alwaysI_register (E := E) (N := invN) (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R)
    (V := lockInvAlive X γ.γt γ.γo γ.γc next curr R) hE Rank.le_rfl $$ [] [] with #IA
  · iapply alwaysI_inv $$ I
  · imodintro
    iintro H
    iunfold lockInv at H
    icases H with (H | H)
    · iexfalso
      iapply ownAlive_full_false $$ AL H
    · iexact H
  imodintro
  unfold isFairLockAliveWith isFairLockWith
  isplitl []
  · iexists next, curr
    isplitr
    · ipureintro
      exact htl
    iframe I K
  · iexists next, curr
    isplitr
    · ipureintro
      exact htl
    iexact IA

theorem isFairLock_register_alive (E : CoPset) (tl : Val) (γ : TicketLockName) (R : IProp GF)
    {r : GF.I} [HasRank R r] (hE : ↑invN ⊆ E) :
    isFairLock tl γ R ⊢ (γ ↪LOCK_AL{.discard}) -∗ |={E}=>m isFairLockAlive tl γ R :=
  isFairLockWith_register_alive .pointsTo E tl γ R hE

end Guarantee

/-! ## Progress of the lock, at the level of traces -/

section Trace

/-- `l ↦ v` in the current state of the trace. -/
def trPointsTo (l : Loc) (v : Val) : TrProp (EventCfg Exp State Empty) :=
  TrProp.state (PointsToSat l (DFrac.own 1) v)

/-- A location holds one value at a time (`HeapLang.pointsToTr_agree`, at a trace). -/
theorem state_pointsToSat_agree {l : Loc} {dq₁ dq₂ : DFrac} {v₁ v₂ : Val}
    {τ : Trace (EventCfg Exp State Empty)}
    (h₁ : TrProp.state (PointsToSat l dq₁ v₁) τ) (h₂ : TrProp.state (PointsToSat l dq₂ v₂) τ) :
    v₁ = v₂ :=
  HeapLang.pointsToTr_agree l dq₁ dq₂ v₁ v₂ τ ⟨h₁, h₂⟩

/-- Release progress of the ticket lock `(next, curr)`: whenever a ticket is taken but not
served out (`curr ↦ c`, `next ↦ n`, `c < n`), `curr` is eventually incremented. So every holder
of the lock eventually releases it. -/
def releaseProgress (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (∀ₜ (n : Int) (c : Int), trPointsTo next (vz n) →ₜ trPointsTo curr (vz c) →ₜ ⌜c < n⌝ₜ →ₜ
    ◇ₜ trPointsTo curr (vz (c + 1)))

theorem lockInvAliveTrSpec_releaseProgress (next curr : Loc) :
    (□ₜ lockInvAliveTrSpec next curr) ⊆ releaseProgress next curr := by
  intro τ h m hm n c hn hc hlt
  obtain ⟨n', c', hn', hc', -, hcase⟩ := h m hm
  obtain rfl : n = n' := by
    simpa [vz] using state_pointsToSat_agree (dq₁ := .own 1) (dq₂ := .own 1) hn hn'
  obtain rfl : c = c' := by
    simpa [vz] using state_pointsToSat_agree (dq₁ := .own 1) (dq₂ := .own q14) hc hc'
  rcases hcase with ⟨h, -⟩ | ⟨-, m', hm', ⟨hpts, -⟩, -⟩
  · exact absurd (show c = n from h) (by have : c < n := hlt; omega)
  · exact ⟨m', hm', hpts, fun _ _ _ => trivial⟩

theorem aliveFairLock_releaseProgress (tl : Val)
    (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ releaseProgress next curr τ := by
  obtain ⟨-, next, curr, htl, hal⟩ := h
  exact ⟨next, curr, htl, lockInvAliveTrSpec_releaseProgress next curr τ hal⟩

/-- `next` never decreases. Only the next ticket carries a `finallyI` (the releasing thread
allocates its obligation), so starvation freedom also needs this: the code ensures it, the
guarantee does not record it (see `Lantana.HeapLang.Examples.TicketLockMono`). -/
def nextMonotone (next : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (∀ₜ n : Int, trPointsTo next (vz n) →ₜ
    □ₜ (∃ₜ n' : Int, trPointsTo next (vz n') ∧ₜ ⌜n ≤ n'⌝ₜ))

/-- Starvation freedom: every pending ticket `t` (`c < t ≤ n`) is eventually served. -/
def starvationFree (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (∀ₜ (n : Int) (c : Int) (t : Int), trPointsTo next (vz n) →ₜ trPointsTo curr (vz c) →ₜ
    ⌜c < t ∧ t ≤ n⌝ₜ →ₜ ◇ₜ trPointsTo curr (vz t))

/-- By induction on `t - c₀`, from any time at which `curr ↦ c₀ < t ≤ next`. -/
theorem releaseProgress_served (next curr : Loc) (k : Nat) (τf : Nat → EventCfg Exp State Empty)
    (t : Int) (hrp : releaseProgress next curr ⟨k, τf⟩) (hmon : nextMonotone next ⟨k, τf⟩) :
    ∀ (d m₀ : Nat) (c₀ : Int), (t - c₀).toNat = d → k ≤ m₀ →
      trPointsTo curr (vz c₀) ⟨m₀, τf⟩ → c₀ < t →
      (∃ n₀ : Int, trPointsTo next (vz n₀) ⟨m₀, τf⟩ ∧ t ≤ n₀) →
      ∃ m', m₀ ≤ m' ∧ trPointsTo curr (vz t) ⟨m', τf⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d IH =>
    intro m₀ c₀ hd hm₀ hc₀ hlt ⟨n₀, hn₀, htn₀⟩
    obtain ⟨m₁, hm₁, hc₁, -⟩ := hrp m₀ hm₀ n₀ c₀ hn₀ hc₀ (by simp only [TrProp.pure]; omega)
    dsimp only at hm₁
    by_cases he : c₀ + 1 = t
    · subst he
      exact ⟨m₁, hm₁, hc₁⟩
    obtain ⟨n₁, hn₁, hle⟩ := hmon m₀ hm₀ n₀ hn₀ m₁ hm₁
    simp only [TrProp.pure] at hle
    obtain ⟨m', hm', ht'⟩ := IH (t - (c₀ + 1)).toNat (by omega) m₁ (c₀ + 1) rfl (by omega) hc₁
      (by omega) ⟨n₁, hn₁, by omega⟩
    exact ⟨m', by omega, ht'⟩

theorem releaseProgress_starvationFree (next curr : Loc) (τ : Trace (EventCfg Exp State Empty))
    (hrp : releaseProgress next curr τ) (hmon : nextMonotone next τ) :
    starvationFree next curr τ := by
  obtain ⟨k, τf⟩ := τ
  intro m hm n c t hn hc ht
  simp only [TrProp.pure] at ht
  obtain ⟨m', hm', ht'⟩ := releaseProgress_served next curr k τf t hrp hmon _ m c rfl hm hc
    ht.1 ⟨n, hn, ht.2⟩
  exact ⟨m', hm', ht', fun _ _ _ => trivial⟩

end Trace

end Lantana.HeapLang.Examples.TicketLock
