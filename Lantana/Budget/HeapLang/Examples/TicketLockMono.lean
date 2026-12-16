/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLockMono
public import Lantana.Budget.HeapLang.Examples.TicketLock

/-! # The ticket lock whose `next` never decreases, with units

The specifications `init_spec`, `release_spec`, `delete_spec` and `acquire_spec` of
`Lantana.HeapLang.Examples.TicketLockMono` with `Budget.unit` in place of a measure: those of
`TicketLock.Budgeted` for a lock invariant that keeps `next` by `TicketLockMono.monoCell`. The
guarantees are those of `TicketLockMono` (its trace specifications, `guar_nextGe`), proved for
the invariant of `TicketLock.Budgeted`.

See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLockMono.Budgeted

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (vz vLock ticketLockN invN eventuallyN tokenN TicketInfo
  TMap q14)
open Lantana.HeapLang.Examples.TicketLock.Budgeted (initDepth releaseDepth deleteDepth acquireDepth)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

/-! ## The invariants

Those of `TicketLock.Budgeted`, whose invariant keeps `next` by `monoCell`. -/

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF] [FairChoices Idx]

/-- The ticket lock `tl` with ghost names `γ`, protecting `R`. -/
def isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  TicketLock.Budgeted.isFairLockWith (monoCell γ.γm) tl γ.toTicketLockName R

instance isFairLock_hasRank (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (isFairLock tl γ R) (Rank.succ (Rank.succ r)) := by
  unfold isFairLock; infer_instance

/-- A lock that cannot be deleted (its holder keeps `γ ↪LOCK_AL{.discard}`). -/
def isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  TicketLock.Budgeted.isFairLockAliveWith (monoCell γ.γm) tl γ.toTicketLockName R

instance isFairLockAlive_hasRank (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (isFairLockAlive tl γ R) (Rank.succ (Rank.succ r)) := by
  unfold isFairLockAlive; infer_instance

instance isFairLock_persistent (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : Persistent (isFairLock (GF := GF) tl γ R) := by
  unfold isFairLock; infer_instance

instance isFairLockAlive_persistent (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : Persistent (isFairLockAlive (GF := GF) tl γ R) := by
  unfold isFairLockAlive; infer_instance

/-- An alive lock is a lock. -/
theorem isFairLockAlive_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : isFairLockAlive (GF := GF) tl γ R ⊢ isFairLock tl γ R :=
  TicketLock.Budgeted.isFairLockAliveWith_isFairLockWith _ tl γ.toTicketLockName R

end Invariant

/-! ## Specifications

Those of `TicketLock.Budgeted` over `monoCell`. -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF] [FairChoices Idx]
open Lantana.HeapLang.Examples.TicketLock (lockToken)

theorem init_spec (L : Layer) (ℓ : Layer) (i : ThreadId) (G : OblIds) (E : CoPset)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&TicketLock.init) #()) @ i; E
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(&tl) ∗
        thCarriers i G ∗ (γ ↪LOCK_AL) ∗ (γ ↪LOCK_CF ℓ) ∗
        (∀ (E₁ : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E₁}=>m isFairLock tl γ R) }}} := by
  iintro %Φ !> Hpre HΦ
  imod MonoZ.own_alloc 0 (by omega) with ⟨%γm, Auth, #Lb⟩
  iapply TicketLock.Budgeted.init_spec_with L ℓ i G E C $$ Hpre
  iintro %tl %γ ⟨HT, HG, AL, CF, %next, Hnext, Hmk⟩
  iapply HΦ $$ %tl %(⟨γ, γm⟩ : TicketLockName)
  iframe HT HG AL CF
  iintro %E₁ %R %r %hR HR
  -- The mono cell, registered for `0`, holds half of `next`.
  icases (pointsTo_halves next _).mp $$ Hnext with ⟨Hnext, Hnext0⟩
  imod nextGe_alloc E₁ γm next 0 $$ Lb [Hnext0 Auth] with #NG
  · iunfold monoInv
    iexists 0
    iframe Auth
    ileft
    iexact Hnext0
  unfold isFairLock
  iapply Hmk $$ %(monoCell γm) %E₁ %R %r %hR [Hnext] HR
  isplitl [Hnext]
  · iexact Hnext
  · iexact NG

theorem release_spec (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId)
    (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.release) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          TicketLock.lockToken γ κu ∗ R ∗ (γ ↪LOCK_AL{dq}) ∗ isFairLock tl γ R }}}
        hl(v(&TicketLock.release) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ (γ ↪LOCK_AL{dq}) }}} :=
  TicketLock.Budgeted.release_spec_with (monoCell γ.γm) L i G tl γ dq R κu E hE C

theorem delete_spec (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId) (E : CoPset)
    (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.delete) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L deleteDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          TicketLock.lockToken γ κu ∗ R ∗ (γ ↪LOCK_AL) ∗ isFairLock tl γ R }}}
        hl(v(&TicketLock.delete) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ R }}} :=
  TicketLock.Budgeted.delete_spec_with (monoCell γ.γm) L i G tl γ R κu E hE C

/-- `acquire` is fair for funds above the lock's layer; it returns the unlock obligation with one
unit of fuel at that layer. -/
theorem acquire_spec (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : IProp GF) {r : GF.I}
    [HasRank R r] (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.acquire) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L acquireDepth ∗ (γ ↪LOCK_AL{dq₁}) ∗
          (γ ↪LOCK_CF{dq₂} ℓ) ∗ isFairLock tl γ R }}}
        hl(v(&TicketLock.acquire) v(&tl)) @ i; E
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ 1 ∗
        (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R }}} :=
  TicketLock.Budgeted.acquire_spec_with (monoCell γ.γm) L i G tl γ dq₁ dq₂ ℓ h R E hE C

end Specs

/-! ## Temporal guarantees

The guarantees of `Lantana.HeapLang.Examples.TicketLockMono`, for the invariants of this file. -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF] [FairChoices Idx]

theorem guar_lockInvAlive (γt γo γc γm : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] :
    ⊢@{IProp GF} TicketLock.Budgeted.lockInvAlive (monoCell γm) γt γo γc next curr R ⊨ₜ
      lockInvAliveTrSpec next curr := by
  unfold TicketLock.Budgeted.lockInvAlive lockInvAliveTrSpec
  iapply guarAt_exists
  iintro %n
  iapply guarAt_exists
  iintro %c
  iapply guarAt_exists_ghost
  iintro %tickets
  iapply guarAt_exists_ghost
  iintro %obls
  iapply guar_sep (Rank.succ_le_succ_iff.mpr (Rank.zero_le r)) Rank.le_rfl
  · iapply guar_sep (Rank.zero_le _) Rank.le_rfl
    · iapply guarAt_stateFact
    · iapply guar_nextGe
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_stateFact
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply TicketLock.guar_pure_weaken (by exact fun h => ⟨h.2.2.1, h.2.2.2⟩)
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.Budgeted.guar_holderSt

theorem guar_lockInv (γt γo γc γa γm : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] :
    ⊢@{IProp GF} TicketLock.Budgeted.lockInv (monoCell γm) γt γo γc γa next curr R ⊨ₜ
      lockInvTrSpec next curr := by
  unfold TicketLock.Budgeted.lockInv lockInvTrSpec
  iapply (guar_or (Rank.zero_le _) Rank.le_rfl :
    _ ⊢ _ -∗ TicketLock.Budgeted.lockInv (monoCell γm) γt γo γc γa next curr R ⊨ₜ _)
  · iapply guarAt_true
  · iapply guar_lockInvAlive

theorem guar_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    ⊢@{IProp GF} isFairLock tl γ R ⊨ₜ fairLockTrSpec tl := by
  unfold isFairLock TicketLock.Budgeted.isFairLockWith fairLockTrSpec
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_pure
  iapply guar_sep Rank.le_rfl Rank.le_rfl
  · iapply guarAt_alwaysI_valid (Rank.lt_succ _)
      (guar_lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R)
  · iapply guarAt_alwaysI_valid (Rank.lt_succ _) (TicketLock.guar_lockTokenInv γ.γo γ.γk curr R)

/-- Clients see the lock's guarantee, not its invariant. -/
instance intoGuarAt_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    IntoGuarAt (Expr := Exp) (State := State) s (isFairLock tl γ R) (fairLockTrSpec tl) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isFairLock tl γ R⟩

theorem guar_isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : ⊢@{IProp GF} isFairLockAlive tl γ R ⊨ₜ aliveFairLockTrSpec tl := by
  unfold isFairLockAlive TicketLock.Budgeted.isFairLockAliveWith aliveFairLockTrSpec
  iapply (guar_sep Rank.le_rfl Rank.le_rfl : _ ⊢ _ -∗ isFairLockAlive tl γ R ⊨ₜ _)
  · iapply (show ⊢@{IProp GF} TicketLock.Budgeted.isFairLockWith (monoCell γ.γm) tl
      γ.toTicketLockName R ⊨ₜ _ from guar_isFairLock tl γ R)
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guarAt_pure
  · iapply guarAt_alwaysIAs_valid (Rank.lt_succ _)
      (guar_lockInvAlive γ.γt γ.γo γ.γc γ.γm next curr R)

instance intoGuarAt_isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    IntoGuarAt (Expr := Exp) (State := State) s (isFairLockAlive tl γ R)
      (aliveFairLockTrSpec tl) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isFairLockAlive tl γ R⟩

/-- A persistent alive token (as the queue keeps) rules out deletion: the lock invariant is
registered under its alive branch. -/
theorem isFairLock_register_alive (E : CoPset) (tl : Val) (γ : TicketLockName) (R : IProp GF)
    {r : GF.I} [HasRank R r] (hE : ↑invN ⊆ E) :
    isFairLock tl γ R ⊢ (γ ↪LOCK_AL{.discard}) -∗ |={E}=>m isFairLockAlive tl γ R :=
  TicketLock.Budgeted.isFairLockWith_register_alive _ E tl γ.toTicketLockName R hE

end Guarantee

end Lantana.HeapLang.Examples.TicketLockMono.Budgeted
