/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLockMono
public import Lantana.Budget.HeapLang.Lib.TicketLock

/-! # The ticket lock with a monotone `next`, paid by units

The specifications of `Lantana.HeapLang.TicketLockMono` with a unit of a depth in place of fuel of
a measure: each is the one of `TicketLock.Budgeted` for a lock invariant that keeps `next` by
`monoCell`, as the original's are those of `TicketLock`. The programs and their depths are the
ticket lock's; the mono cell, the handles, their guarantees and the properties of the runs are
the original's.

## Main statements
`init_spec`, `release_spec`, `delete_spec`, `acquire_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLockMono.Budgeted
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (IntMap TicketInfo init acquire release delete lockToken)
open Lantana.HeapLang.TicketLock.Budgeted (initDepth releaseDepth deleteDepth acquireDepth)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure

section Specs
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap MonoNat) S.Base]

/-- `init`: the caller gets the alive token and the level `ℓ` of the lock, and makes the lock
from the meaning of the protected resource; the mono cell is allocated at `0`. The call is paid
by a unit of `initDepth` for each obligation of the bill `D` of the thread. -/
theorem init_spec (L ℓ : Layer) (i : ThreadId) (D : OblIds) (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L initDepth }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (tl : Val) (γ : TicketLockName), RET tl; thCarriers i D ∗ (γ.γa ↪VAR ()) ∗
        lockLevel γ.γc (.own 1) ℓ ∗
        ∀ (E₁ : NSet Name) (R : S.Code), R.pred G -∗ |={E₁}=>m[G] isFairLock tl γ R }} := by
  lwp_start
  iintro Hpre HΦ
  imod monoZ_alloc 0 (by omega) with ⟨%γm, Auth, #Lb⟩
  lwp_apply TicketLock.Budgeted.init_spec_with L ℓ i D G $$ [$Hpre] with
    %tl %γ ⟨HT, HD, AL, CF, %next, Hnext, Hmk⟩
  iapply HΦ $$ %tl %⟨γ, γm⟩
  iframe HT HD AL CF
  iintro %E₁ %R HR
  ieval (rewrite [← Qp.half_add_half 1]) at Hnext
  icases Hnext with ⟨Hnext, Hnext0⟩
  imod nextGe_alloc γm next 0 $$ Lb [Auth Hnext0] with #NG
  · iexists 0
    iframe Auth
    ileft
    iexact Hnext0
  unfold isFairLock
  iapply Hmk $$ %(monoCell γm) %E₁ %R [Hnext] HR
  isplitl [Hnext]
  · iexact Hnext
  · iexact NG

/-- `release` serves the next ticket, as `TicketLock.Budgeted.release_spec_with`. -/
theorem release_spec (L : Layer) (i : ThreadId) (D : OblIds) (p : Parent) (K : OblIds)
    (tl : Val) (γ : TicketLockName) (dq : DFrac) (κu : OblId) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L releaseDepth ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken γ κu ∗ P G ∗ (γ.γa ↪VAR{dq} ()) ∗ isFairLock tl γ R }}
      hl(v(&release) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) ∗
        (γ.γa ↪VAR{dq} ()) }} :=
  TicketLock.Budgeted.release_spec_with L (monoCell γ.γm) i D p K tl γ dq κu R G

/-- `delete` serves the next ticket and frees both cells, as
`TicketLock.Budgeted.delete_spec_with`. -/
theorem delete_spec (L : Layer) (i : ThreadId) (D : OblIds) (p : Parent) (K : OblIds)
    (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L deleteDepth ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken γ κu ∗ P G ∗ (γ.γa ↪VAR ()) ∗ isFairLock tl γ R }}
      hl(v(&delete) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) ∗ P G }} :=
  TicketLock.Budgeted.delete_spec_with L (monoCell γ.γm) i D p K tl γ κu R G

/-- `acquire` takes a ticket and waits, as `TicketLock.Budgeted.acquire_spec_with`: the unlock
obligation comes back with a unit of the depth `d` that the caller chooses. -/
theorem acquire_spec (L : Layer) (d : Depth) (i : ThreadId) (D : OblIds) (tl : Val)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L acquireDepth ∗ thKids i D ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ isFairLock tl γ R }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); ⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗
        thKids i (D.insert κu) ∗ oblKids κu ∅ ∗ Budget.unit {κu} ℓ d ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ P G }} :=
  TicketLock.Budgeted.acquire_spec_with L (monoCell γ.γm) d i D tl γ dq₁ dq₂ ℓ h R G

end Specs

end Lantana.HeapLang.TicketLockMono.Budgeted

end
