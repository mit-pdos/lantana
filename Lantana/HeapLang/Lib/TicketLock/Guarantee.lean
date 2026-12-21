/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock.Invariant

/-! # The ticket lock: guarantees and runs

The guarantees of the lock keep the trace content of its invariants (`next`, `curr` and the
holder's finally) and drop the ghost conjuncts and the protected resource; they are stated for
the lock whose invariant keeps the points-to of `next`. A lock that cannot be deleted registers
its invariant with the canonical property of its alive branch. On the runs, such a lock makes
release progress, and with `next` monotone, which this guarantee does not record, it is
starvation free.

## Main statements
`guar_isFairLock`, `guar_isFairLockAlive`, `isFairLockWith_register_alive`,
`aliveFairLock_releaseProgress`, `releaseProgress_starvationFree` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The trace properties -/

/-- The holder will increment `curr`. -/
abbrev releasedTrSpec (curr : Loc) (c : Int) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ (pointsToTr curr (vz (c + 1)) (.own Qp.threeQuarters) ∧ₜ ⌜True⌝ₜ)

/-- The holder part of the alive lock invariant: free, or ticket `c + 1` will be released. -/
def holderTrSpec (curr : Loc) (c n : Int) : TrProp (EventCfg Exp State Empty) :=
  (⌜c = n⌝ₜ ∧ₜ pointsToTr curr (vz c) (.own Qp.threeQuarters) ∧ₜ ⌜True⌝ₜ) ∨ₜ
    (⌜c < n⌝ₜ ∧ₜ releasedTrSpec curr c)

/-- The guarantee of the alive branch of the lock invariant. -/
def lockInvAliveTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (n : Int) (c : Int), pointsToTr next (vz n) ∧ₜ pointsToTr curr (vz c) (.own Qp.quarter) ∧ₜ
    ⌜0 ≤ c ∧ c ≤ n⌝ₜ ∧ₜ holderTrSpec curr c n

/-- The guarantee of the lock invariant: its left disjunct (a deleted lock) is ghost state. -/
def lockInvTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∨ₜ lockInvAliveTrSpec next curr

/-- The guarantee of the token's invariant: nobody holds the lock (ghost state), or its holder
will increment `curr`. -/
def lockTokenInvTrSpec (curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ c : Int, ⌜True⌝ₜ ∨ₜ (pointsToTr curr (vz c) (.own Qp.threeQuarters) ∧ₜ releasedTrSpec curr c)

/-- The guarantee of `isFairLock`, vacuous on the runs since the lock can be deleted; see
`guar_isFairLockAlive`. -/
def fairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvTrSpec next curr ∧ₜ
    □ₜ lockTokenInvTrSpec curr

/-- The guarantee of a lock that cannot be deleted. -/
def aliveFairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  fairLockTrSpec tl ∧ₜ
    ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvAliveTrSpec next curr

/-! ## The guarantees

The contents of the invariants are read at the level `1` of their always, above the level `0` of
the holders' finally; the handles at the level `2`. -/

section Guarantee
variable {S : Sig}

theorem guar_finally_released (G : S.Know) (κ : OblId) (q : Qp) (curr : Loc) (c : Int)
    (R : S.Code) :
    ⊢ finallyI 0 eventuallyN κ q (released curr c R) ⊨ₜ[1][G] releasedTrSpec curr c :=
  IntoGuarAt.into_guar

theorem guar_holderSt [GhostMapIn Int TicketInfo IntMap S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    (G : S.Know) (γt γo γc : GName) (curr : Loc) (R : S.Code) (c n : Int) :
    ∀ {Q : S.Know → S.iProp} [(holderSt γt γo γc curr R c n).Means Q],
      ⊢ Q G ⊨ₜ[1][G] holderTrSpec curr c n := by
  have h' : (holderSt γt γo γc curr R c n).Means _ := inferInstance
  intro Q h
  obtain rfl := h.pred_eq.symm.trans h'.pred_eq
  unfold holderTrSpec
  iapply guarAt_or
  · iapply IntoGuarAt.into_guar
  iapply guarAt_sep
  · iapply guarAt_pure
  iapply guarAt_exists_ghost
  iintro %ℓ
  iapply guarAt_exists_ghost
  iintro %κ
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_right
  iapply guar_finally_released

theorem guar_lockInvAlive [GhostMapIn Int TicketInfo IntMap S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    (G : S.Know) (γt γo γc : GName) (next curr : Loc) (R : S.Code) :
    ∀ {Q : S.Know → S.iProp} [(lockInvAlive NextCell.pointsTo γt γo γc next curr R).Means Q],
      ⊢ Q G ⊨ₜ[1][G] lockInvAliveTrSpec next curr := by
  have h' : (lockInvAlive NextCell.pointsTo γt γo γc next curr R).Means _ := inferInstance
  intro Q h
  obtain rfl := h.pred_eq.symm.trans h'.pred_eq
  unfold lockInvAliveTrSpec
  iapply guarAt_exists
  iintro %n
  iapply guarAt_exists
  iintro %c
  iapply guarAt_exists_ghost
  iintro %tickets
  iapply guarAt_exists_ghost
  iintro %obls
  iapply guarAt_sep
  · iapply IntoGuarAt.into_guar
  iapply guarAt_sep
  · iapply IntoGuarAt.into_guar
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply guarAt_sep
  · iapply guarAt_pure_weaken
    exact fun h => ⟨h.2.2.1, h.2.2.2⟩
  iapply guarAt_sep_drop_left
  iapply guar_holderSt G γt γo γc curr R c n

theorem guar_lockInv [GhostMapIn Int TicketInfo IntMap S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    [Component (GenMap (GhostVarR Unit)) S.Base] (G : S.Know) (γt γo γc γa : GName)
    (next curr : Loc) (R : S.Code) :
    ∀ {Q : S.Know → S.iProp} [(lockInv NextCell.pointsTo γt γo γc γa next curr R).Means Q],
      ⊢ Q G ⊨ₜ[1][G] lockInvTrSpec next curr := by
  have h' : (lockInv NextCell.pointsTo γt γo γc γa next curr R).Means _ := inferInstance
  intro Q h
  obtain rfl := h.pred_eq.symm.trans h'.pred_eq
  unfold lockInvTrSpec
  iapply guarAt_or
  · iapply guarAt_true
  · iapply guar_lockInvAlive G γt γo γc next curr R

theorem guar_lockTokenInv [Component (GenMap (GhostVarR Int)) S.Base]
    [GhostMapIn Int (Option OblId) IntMap S.Base] (G : S.Know) (γo γk : GName) (curr : Loc)
    (R : S.Code) :
    ∀ {Q : S.Know → S.iProp} [(lockTokenInv γo γk curr R).Means Q],
      ⊢ Q G ⊨ₜ[1][G] lockTokenInvTrSpec curr := by
  have h' : (lockTokenInv γo γk curr R).Means _ := inferInstance
  intro Q h
  obtain rfl := h.pred_eq.symm.trans h'.pred_eq
  unfold lockTokenInvTrSpec
  iapply guarAt_exists
  iintro %c
  iapply guarAt_or
  · iapply guarAt_true
  iapply guarAt_exists_ghost
  iintro %κ
  iapply guarAt_sep_drop_left
  iapply guarAt_sep
  · iapply IntoGuarAt.into_guar
  iapply guarAt_sep_drop_left
  iapply guar_finally_released

variable [GhostMapIn Int TicketInfo IntMap S.Base] [GhostMapIn Int (Option OblId) IntMap S.Base]
  [Component (GenMap (GhostVarR Int)) S.Base] [Component (GenMap LockLevelR) S.Base]
  [Component (GenMap (GhostVarR Unit)) S.Base]

/-- The guarantee of the handle as an instance, for the guarantees of the formulas that hold a
lock. -/
instance guarOfAt_isFairLock (G : S.Know) (tl : Val) (γ : TicketLockName) (R : S.Code)
    {t : Ordinal.{0}} [hst : RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFairLock tl γ R) (fairLockTrSpec tl) := ⟨by
  have h1t : (1 : Ordinal.{0}) < t := Rank.succ_le_iff.mp hst.le
  unfold isFairLock isFairLockWith fairLockTrSpec
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guarAt_sep
  · iapply guarAt_pure
  iapply guarAt_sep
  · iapply Level.guar_alwaysI_valid h1t fun G' => guar_lockInv G' γ.γt γ.γo γ.γc γ.γa next curr R
  · iapply Level.guar_alwaysI_valid h1t fun G' => guar_lockTokenInv G' γ.γo γ.γk curr R⟩

theorem guar_isFairLock (tl : Val) (γ : TicketLockName) (R : S.Code) :
    ⊢ isFairLock tl γ R ⊨ₜ[2] fairLockTrSpec tl :=
  GuarOfAt.guar_of

/-- The guarantee of a lock that cannot be deleted as an instance. -/
instance guarOfAt_isFairLockAlive (G : S.Know) (tl : Val) (γ : TicketLockName) (R : S.Code)
    {t : Ordinal.{0}} [hst : RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFairLockAlive tl γ R) (aliveFairLockTrSpec tl) := ⟨by
  have h1t : (1 : Ordinal.{0}) < t := Rank.succ_le_iff.mp hst.le
  unfold isFairLockAlive isFairLockAliveWith aliveFairLockTrSpec
  iapply guarAt_sep
  · iapply (GuarOfAt.guar_of (P := isFairLock tl γ R))
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guarAt_sep
  · iapply guarAt_pure
  iapply (guarAt_alwaysIGuarAt h1t).trans (guarAt_weaken (TrProp.always_mono (Level.canon_le
    fun G' => guar_lockInvAlive G' γ.γt γ.γo γ.γc next curr R)))⟩

theorem guar_isFairLockAlive (tl : Val) (γ : TicketLockName) (R : S.Code) :
    ⊢ isFairLockAlive tl γ R ⊨ₜ[2] aliveFairLockTrSpec tl :=
  GuarOfAt.guar_of

/-- A discarded alive token rules out deletion, hence the left disjunct of `lockInv`: the lock
invariant is registered with the canonical property of its alive branch. -/
theorem isFairLockWith_register_alive {G : S.Know} {E : NSet Name} (X : NextCell S) (tl : Val)
    (γ : TicketLockName) (R : S.Code) (hE : ↑invN ⊆ E := by solve_ndisj) :
    isFairLockWith X tl γ R ⊢ (γ.γa ↪VAR{.discard} ()) -∗ |={E}=>m[G]
      isFairLockAliveWith X tl γ R := by
  iintro #H #AL
  unfold isFairLockWith
  icases H with ⟨%next, %curr, %htl, #I, #K⟩
  imod alwaysIGuarAt_register (β := S.bound) (d := S.level.dec G) (s := 1)
    (c := ⟨S.rank, (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R).form⟩)
    ((lockInv X γ.γt γ.γo γ.γc γ.γa next curr R).dec_means G) hE $$ [I] [] with #IA
  · rw [Code.invAt_form]
    iapply Level.alwaysI_handle $$ I
  · iapply guarAt_or_excl _ _ _ ghostVar_full_false $$ AL
    iapply Level.guarAt_canon 1 (lockInvAlive X γ.γt γ.γo γ.γc next curr R) G
  imodintro
  unfold isFairLockAliveWith isFairLockWith
  isplitl []
  · iexists next, curr
    iframe I K
    ipureintro
    exact htl
  · iexists next, curr
    iframe IA
    ipureintro
    exact htl

theorem isFairLock_register_alive {G : S.Know} {E : NSet Name} (tl : Val) (γ : TicketLockName)
    (R : S.Code) (hE : ↑invN ⊆ E := by solve_ndisj) :
    isFairLock tl γ R ⊢ (γ.γa ↪VAR{.discard} ()) -∗ |={E}=>m[G] isFairLockAlive tl γ R :=
  isFairLockWith_register_alive NextCell.pointsTo tl γ R hE

end Guarantee

/-! ## The runs -/

/-- Release progress of the ticket lock `(next, curr)`: whenever a ticket is taken but not
served out (`curr ↦ c`, `next ↦ n`, `c < n`), `curr` is eventually incremented. So every holder
of the lock eventually releases it. -/
def releaseProgress (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (∀ₜ (n : Int) (c : Int), pointsToTr next (vz n) →ₜ pointsToTr curr (vz c) →ₜ ⌜c < n⌝ₜ →ₜ
    ◇ₜ pointsToTr curr (vz (c + 1)))

theorem lockInvAliveTrSpec_releaseProgress (next curr : Loc) :
    (□ₜ lockInvAliveTrSpec next curr) ⊆ releaseProgress next curr := by
  intro τ h m hm n c hn hc hlt
  obtain ⟨n', c', hn', hc', -, hcase⟩ := h m hm
  obtain rfl : n = n' := by
    simpa [vz] using pointsToTr_agree (dq₁ := .own 1) (dq₂ := .own 1) hn hn'
  obtain rfl : c = c' := by
    simpa [vz] using pointsToTr_agree (dq₁ := .own 1) (dq₂ := .own Qp.quarter) hc hc'
  rcases hcase with ⟨h, -⟩ | ⟨-, m', hm', ⟨hpts, -⟩, -⟩
  · exact absurd (show c = n from h) (by have : c < n := hlt; omega)
  · exact ⟨m', hm', hpts, fun _ _ _ => trivial⟩

theorem aliveFairLock_releaseProgress (tl : Val)
    (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ releaseProgress next curr τ := by
  obtain ⟨-, next, curr, htl, hal⟩ := h
  exact ⟨next, curr, htl, lockInvAliveTrSpec_releaseProgress next curr τ hal⟩

/-- `next` never decreases. Only the next ticket carries a finally (the releasing thread
allocates its obligation), so starvation freedom also needs this: the code ensures it, the
guarantee does not record it. -/
def nextMonotone (next : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (∀ₜ n : Int, pointsToTr next (vz n) →ₜ
    □ₜ (∃ₜ n' : Int, pointsToTr next (vz n') ∧ₜ ⌜n ≤ n'⌝ₜ))

/-- Starvation freedom: every pending ticket `t` (`c < t ≤ n`) is eventually served. -/
def starvationFree (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (∀ₜ (n : Int) (c : Int) (t : Int), pointsToTr next (vz n) →ₜ pointsToTr curr (vz c) →ₜ
    ⌜c < t ∧ t ≤ n⌝ₜ →ₜ ◇ₜ pointsToTr curr (vz t))

/-- By induction on `t - c₀`, from any time at which `curr ↦ c₀ < t ≤ next`. -/
theorem releaseProgress_served (next curr : Loc) (k : Nat) (τf : Nat → EventCfg Exp State Empty)
    (t : Int) (hrp : releaseProgress next curr ⟨k, τf⟩) (hmon : nextMonotone next ⟨k, τf⟩) :
    ∀ (d m₀ : Nat) (c₀ : Int), (t - c₀).toNat = d → k ≤ m₀ →
      (pointsToTr curr (vz c₀)) ⟨m₀, τf⟩ → c₀ < t →
      (∃ n₀ : Int, (pointsToTr next (vz n₀)) ⟨m₀, τf⟩ ∧ t ≤ n₀) →
      ∃ m', m₀ ≤ m' ∧ (pointsToTr curr (vz t)) ⟨m', τf⟩ := by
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

end Lantana.HeapLang.TicketLock

end
