/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock
public import Lantana.Budget.HeapLang.ProofMode
public import Lantana.Budget.Core.Ranks

/-! # The ticket lock with units: invariant

The invariant of `TicketLock` with one unit of fuel in the next owner's unlock obligation
(`nextOwner`): the holder's part `holderSt`, `lockInvAlive` over a `NextCell`, `lockInv`,
`isFairLockWith` and `isFairLockAliveWith`, and `isFairLock` and `isFairLockAlive` at the
points-to. The program, the ghost state, the lock token's invariant and the state of the tickets
are those of `TicketLock`.

See `Lantana/Budget/HeapLang/Examples/TicketLock.lean` for an overview.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock.Budgeted

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

/-! ## The invariants -/

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx]

/-- The next owner, not yet aware of its turn: its container `g` holds the unlock obligation `κ`
that the releasing thread allocated, with one unit of fuel, and the lock's resources. -/
def nextOwner (γt : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r] (c : Int)
    (ℓ : Layer) (κ : OblId) : IProp GF :=
  iprop(∃ (g : OblId) (μ : Measure),
    (γt ↪◯MAP[c + 1]{.own (1 : Qp).half} (some (g, ℓ, μ) : TicketInfo)) ∗
    finallyI eventuallyN κ (1 : Qp).half (released curr c R) ∗ oblKids g {κ} ∗ oblKids κ ∅ ∗
    Obl.fuel κ ℓ 1 ∗ curr ↦{.own q34} some (vz c) ∗ R)

instance nextOwner_hasRank (γt : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r]
    (c : Int) (ℓ : Layer) (κ : OblId) : HasRank (nextOwner γt curr R c ℓ κ) (Rank.succ r) := by
  unfold nextOwner; infer_instance

/-- The lock is free (`c = n`), or ticket `c + 1` holds it or is about to, with its unlock
obligation `κ`. -/
def holderSt (γt γo γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r]
    (c n : Int) : IProp GF :=
  iprop((⌜c = n⌝ ∗ curr ↦{.own q34} some (vz c) ∗ R) ∨
    (⌜c < n⌝ ∗ ∃ (ℓ : Layer) (κ : OblId), layerLb γc ℓ ∗ Wit.layer κ ℓ ∗
      (γo ↪◯MAP[c + 1]{.discard} some κ) ∗
        finallyI eventuallyN κ (1 : Qp).half (released curr c R) ∗
      (nextOwner γt curr R c ℓ κ ∨ (γt ↪◯MAP[c + 1]{.discard} (none : TicketInfo)))))

instance holderSt_hasRank (γt γo γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] (c n : Int) : HasRank (holderSt γt γo γc curr R c n) (Rank.succ r) := by
  unfold holderSt; infer_instance

/-- The alive branch of the lock invariant, which keeps `next` by `X`. -/
def lockInvAlive (X : NextCell GF) (γt γo γc : GName) (next curr : Loc) (R : IProp GF)
    {r : GF.I} [HasRank R r] : IProp GF :=
  iprop(∃ (n c : Int) (tickets : TMap TicketInfo) (obls : TMap (Option OblId)),
    X.own next n ∗ curr ↦{.own q14} some (vz c) ∗ (γt ↪●MAP tickets) ∗
    (γo ↪●MAP obls) ∗
    ⌜(∀ t, (get? tickets t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧
      (∀ t, (get? obls t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧ 0 ≤ c ∧ c ≤ n⌝ ∗
    ([∗map] t ↦ _x ∈ tickets, ticketSt γt γo γc c n t) ∗ holderSt γt γo γc curr R c n)

instance lockInvAlive_hasRank (X : NextCell GF) (γt γo γc : GName) (next curr : Loc)
    (R : IProp GF) {r : GF.I} [HasRank R r] :
    HasRank (lockInvAlive X γt γo γc next curr R) (Rank.succ r) := by
  unfold lockInvAlive; infer_instance

/-- The lock invariant: deleted (the full alive token), or alive. -/
def lockInv (X : NextCell GF) (γt γo γc γa : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] : IProp GF :=
  iprop((γa ↪VAR ()) ∨ lockInvAlive X γt γo γc next curr R)

instance lockInv_hasRank (X : NextCell GF) (γt γo γc γa : GName) (next curr : Loc)
    (R : IProp GF) {r : GF.I} [HasRank R r] :
    HasRank (lockInv X γt γo γc γa next curr R) (Rank.succ r) := by
  unfold lockInv; infer_instance

/-- The ticket lock `tl` with ghost names `γ`, protecting `R`, whose invariant keeps `next` by
`X`. -/
def isFairLockWith (X : NextCell GF) (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : IProp GF :=
  iprop(∃ next curr : Loc, ⌜tl = vLock next curr⌝ ∗
    alwaysI invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) ∗
    alwaysI tokenN (lockTokenInv γ.γo γ.γk curr R))

instance isFairLockWith_hasRank (X : NextCell GF) (tl : Val) (γ : TicketLockName) (R : IProp GF)
    {r : GF.I} [HasRank R r] :
    HasRank (isFairLockWith X tl γ R) (Rank.succ (Rank.succ r)) := by
  unfold isFairLockWith; infer_instance

/-- A lock that cannot be deleted (its holder keeps `γ ↪LOCK_AL{.discard}`): the lock invariant
is registered under its alive branch, so that the trace sees it. -/
def isFairLockAliveWith (X : NextCell GF) (tl : Val) (γ : TicketLockName) (R : IProp GF)
    {r : GF.I} [HasRank R r] : IProp GF :=
  iprop(isFairLockWith X tl γ R ∗ ∃ next curr : Loc, ⌜tl = vLock next curr⌝ ∗
    alwaysIAs invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R)
      (lockInvAlive X γ.γt γ.γo γ.γc next curr R))

instance isFairLockAliveWith_hasRank (X : NextCell GF) (tl : Val) (γ : TicketLockName)
    (R : IProp GF) {r : GF.I} [HasRank R r] :
    HasRank (isFairLockAliveWith X tl γ R) (Rank.succ (Rank.succ r)) := by
  unfold isFairLockAliveWith; infer_instance

instance isFairLockWith_persistent (X : NextCell GF) (tl : Val) (γ : TicketLockName)
    (R : IProp GF) {r : GF.I} [HasRank R r] : Persistent (isFairLockWith X tl γ R) := by
  unfold isFairLockWith; infer_instance

instance isFairLockAliveWith_persistent (X : NextCell GF) (tl : Val) (γ : TicketLockName)
    (R : IProp GF) {r : GF.I} [HasRank R r] : Persistent (isFairLockAliveWith X tl γ R) := by
  unfold isFairLockAliveWith; infer_instance

theorem isFairLockAliveWith_isFairLockWith (X : NextCell GF) (tl : Val) (γ : TicketLockName)
    (R : IProp GF) {r : GF.I} [HasRank R r] :
    isFairLockAliveWith X tl γ R ⊢ isFairLockWith X tl γ R := by
  unfold isFairLockAliveWith
  iintro ⟨H, -⟩
  iexact H

/-- The ticket lock `tl` with ghost names `γ`, protecting `R`. -/
def isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  isFairLockWith .pointsTo tl γ R

instance isFairLock_hasRank (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (isFairLock tl γ R) (Rank.succ (Rank.succ r)) := by
  unfold isFairLock; infer_instance

/-- A lock that cannot be deleted. -/
def isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  isFairLockAliveWith .pointsTo tl γ R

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
  isFairLockAliveWith_isFairLockWith .pointsTo tl γ R

/-- A ticket is taken: the bound `n` grows. -/
theorem holderSt_mono_n (γt γo γc : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r]
    {c n : Int} (h : c < n) :
    holderSt (GF := GF) γt γo γc curr R c n ⊢ holderSt γt γo γc curr R c (n + 1) := by
  unfold holderSt
  iintro (⟨%h', -⟩ | ⟨%h', H⟩)
  · iexfalso
    ipureintro
    omega
  · iright
    iframe H
    ipureintro
    omega

end Invariant

end Lantana.HeapLang.Examples.TicketLock.Budgeted
