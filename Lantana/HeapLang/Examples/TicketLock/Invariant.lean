/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.GhostVar
public import Lantana.BaseLogic.Ghost.Lib.GhostMap
public import Lantana.Algebra.AuthMra
public import Lantana.BaseLogic.Ranks
public import Lantana.HeapLang.Examples.Lib

/-! # The ticket lock: program, ghost state and invariant

The program of the ticket lock (`init`, `acquire`, `release`, `delete` on the pair `(next, curr)`),
its ghost state (`TicketLockG`, the names `TicketLockName`, the alive token `γ ↪LOCK_AL` and the
layer `γ ↪LOCK_CF ℓ`) and its invariants: the lock token's `lockTokenInv`, the state `ticketSt` of
each ticket, the holder's part `holderSt`, and `lockInvAlive`, which keeps `next` by a `NextCell`
(the points-to here, half of it beside a mono cell in `TicketLockMono`). `isFairLockWith` and
`isFairLockAliveWith` are the lock at any `NextCell`, `isFairLock` and `isFairLockAlive` at the
points-to. The lemmas on the tickets that the specifications use close the file.

See `Lantana/HeapLang/Examples/TicketLock.lean` for an overview of the lock.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

/-! ## The program -/

/-- `λ _, (ref 0, ref 0)`: the pair `(next, curr)` of the next ticket and the ticket served. -/
def init : Val := hl_val(λ _, (ref(#0), ref(#0)))

/-- Take a ticket (`faa next 1`) and wait until it is served. -/
def acquire : Val := hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
  let my := faa(next, #1); (rec loop _ := if !curr = my then #() else loop #()) #())

/-- Serve the next ticket. -/
def release : Val := hl_val(λ lnc, let curr := snd(lnc); curr ← !curr + #1)

/-- Increment `curr` as `release` does (this discharges the holder's `finallyI`), then free
both cells. -/
def delete : Val := hl_val(λ lnc, let next := fst(lnc); let curr := snd(lnc);
  curr ← !curr + #1; free(next); free(curr))

/-- The integer `n` as a value. -/
abbrev vz (n : Int) : Val := .lit (.int n)

/-- The lock `(next, curr)`. -/
abbrev vLock (next curr : Loc) : Val := .pair (.lit (.loc next)) (.lit (.loc curr))

/-- The namespaces of the lock. -/
def ticketLockN : Namespace := nroot.@"ticket_lock"
def invN : Namespace := ticketLockN.@"inv"
def eventuallyN : Namespace := ticketLockN.@"ev"
def tokenN : Namespace := ticketLockN.@"token"

theorem invN_subset {E : CoPset} (h : ↑ticketLockN ⊆ E) : (↑invN : CoPset) ⊆ E :=
  nclose_subseteq' _ h

theorem tokenN_subset {E : CoPset} (h : ↑ticketLockN ⊆ E) : (↑tokenN : CoPset) ⊆ E :=
  nclose_subseteq' _ h

/-- The events' namespace is outside the invariant's. -/
theorem eventuallyN_subset {E : CoPset} (h : ↑ticketLockN ⊆ E) :
    (↑eventuallyN : CoPset) ⊆ E \ ↑invN := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨nclose_subseteq' _ h p hp, fun h' => ?_⟩
  exact ndot_ne_disjoint ticketLockN (by decide : "ev" ≠ "inv") p ⟨hp, h'⟩

/-! ## Ghost state -/

/-- What the ticket map records of a waiting ticket: its container, the layer of the container
and the measure of the unlock obligation it will get; `none` once served. -/
abbrev TicketInfo := Option (OblId × Layer × Measure)

/-- Finite maps from tickets. -/
abbrev TMap (V : Type _) := Std.ExtTreeMap Int V compare

/-- The cameras of the ticket lock: the ticket map, the map of unlock obligations, the ghost
variable of the lock token, the authoritative layer of the lock (`AuthMra` on layers) and the
alive token (a ghost variable of `Unit`). -/
class TicketLockG (GF : WorldSig) where
  [ticketG : GhostMapG GF Int TicketInfo (Std.ExtTreeMap Int · compare)]
  [oblG : GhostMapG GF Int (Option OblId) (Std.ExtTreeMap Int · compare)]
  [tokenG : GhostVarG GF Int]
  configG : ElemG GF (AuthMra (α := Layer) (· ≤ ·))
  [aliveG : GhostVarG GF Unit]

attribute [reducible, instance] TicketLockG.ticketG TicketLockG.oblG TicketLockG.tokenG
  TicketLockG.configG TicketLockG.aliveG

structure TicketLockName where
  /-- The ticket map. -/
  γt : GName
  /-- The map of unlock obligations. -/
  γo : GName
  /-- The lock token. -/
  γk : GName
  /-- The layer of the lock. -/
  γc : GName
  /-- The alive token. -/
  γa : GName

section Ghost
variable {GF : WorldSig} [TicketLockG GF]

/-- The alive token: the full one deletes the lock. -/
def ownAlive (γ : TicketLockName) (dq : DFrac) : IProp GF :=
  ghost_var γ.γa dq ()

/-- The layer of the lock. -/
def ownLayer (γ : TicketLockName) (ℓ : Layer) (dq : DFrac) : IProp GF :=
  iOwn (E := TicketLockG.configG) γ.γc (●AM{dq}[(· ≤ ·)] ℓ)

/-- A lower bound of the layer of the lock. -/
def layerLb (γc : GName) (ℓ : Layer) : IProp GF :=
  iOwn (E := TicketLockG.configG) γc (◯AM[(· ≤ ·)] ℓ)

instance ownAlive_discard_persistent (γ : TicketLockName) :
    Persistent (ownAlive (GF := GF) γ .discard) := by
  unfold ownAlive; infer_instance

instance layerLb_persistent (γc : GName) (ℓ : Layer) : Persistent (layerLb (GF := GF) γc ℓ) := by
  unfold layerLb; infer_instance

/-- The discarded layer of a lock is persistent. -/
instance ownLayer_discard_persistent (γ : TicketLockName) (ℓ : Layer) :
    Persistent (ownLayer (GF := GF) γ ℓ .discard) := by
  unfold ownLayer; infer_instance

instance ownAlive_hasRank (γ : TicketLockName) (dq : DFrac) :
    HasRank (ownAlive (GF := GF) γ dq) Rank.zero := by
  unfold ownAlive; infer_instance

instance ownLayer_hasRank (γ : TicketLockName) (ℓ : Layer) (dq : DFrac) :
    HasRank (ownLayer (GF := GF) γ ℓ dq) Rank.zero := by
  unfold ownLayer; infer_instance

instance layerLb_hasRank (γc : GName) (ℓ : Layer) :
    HasRank (layerLb (GF := GF) γc ℓ) Rank.zero := by
  unfold layerLb; infer_instance

@[inherit_doc ownAlive] notation γ " ↪LOCK_AL{" dq "}" => ownAlive γ dq
@[inherit_doc ownAlive] notation γ " ↪LOCK_AL" => ownAlive γ (DFrac.own 1)
@[inherit_doc ownLayer] notation γ " ↪LOCK_CF{" dq "} " l => ownLayer γ l dq
@[inherit_doc ownLayer] notation γ " ↪LOCK_CF " l => ownLayer γ l (DFrac.own 1)

/-! ### Ghost-state lemmas -/

theorem lock_alive_persist (γ : TicketLockName) (dq : DFrac) :
    (γ ↪LOCK_AL{dq}) ⊢@{IProp GF} |==> γ ↪LOCK_AL{.discard} := by
  unfold ownAlive
  iintro H
  iapply ghost_var_persist $$ H

/-- An alive token and the full one (the deleted lock) are incompatible. -/
theorem ownAlive_full_false (γ : TicketLockName) (dq : DFrac) :
    (γ ↪LOCK_AL{dq}) ⊢@{IProp GF} (γ.γa ↪VAR ()) -∗ False := by
  unfold ownAlive
  iintro H1 H2
  iapply ghost_var_full_false $$ H1 H2

theorem lock_reconfig (γ : TicketLockName) {ℓ₁ ℓ₂ : Layer} (h : ℓ₁ ≤ ℓ₂) :
    (γ ↪LOCK_CF ℓ₁) ⊢@{IProp GF} |==> γ ↪LOCK_CF ℓ₂ := by
  unfold ownLayer
  exact iOwn_update (AuthMra.update h)

theorem lock_config_persist (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) :
    (γ ↪LOCK_CF{dq} ℓ) ⊢@{IProp GF} |==> γ ↪LOCK_CF{.discard} ℓ := by
  unfold ownLayer
  exact iOwn_update (AuthMra.auth_persist ℓ dq)

theorem lock_config_valid (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ₁ ℓ₂ : Layer) :
    (γ ↪LOCK_CF{dq₁} ℓ₁) ⊢@{IProp GF} (γ ↪LOCK_CF{dq₂} ℓ₂) -∗ ⌜✓ (dq₁ • dq₂) ∧ ℓ₁ = ℓ₂⌝ := by
  unfold ownLayer
  iintro H1 H2
  icombine H1 H2 gives %h
  ipureintro
  exact AuthMra.auth_dfrac_op_valid.mp h

/-- The layer of the lock is above its lower bounds. -/
theorem ownLayer_lb (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) :
    (γ ↪LOCK_CF{dq} ℓ) ⊢@{IProp GF} (γ ↪LOCK_CF{dq} ℓ) ∗ layerLb γ.γc ℓ := by
  unfold ownLayer layerLb
  refine (BIBase.BiEntails.of_eq ?_).1.trans iOwn_op.1
  exact congrArg _ (AuthMra.auth_know_op dq ℓ)

theorem ownLayer_lb_le (γ : TicketLockName) (dq : DFrac) (ℓ ℓ' : Layer) :
    (γ ↪LOCK_CF{dq} ℓ) ⊢@{IProp GF} layerLb γ.γc ℓ' -∗ ⌜ℓ' ≤ ℓ⌝ ∗ (γ ↪LOCK_CF{dq} ℓ) := by
  unfold ownLayer layerLb
  iintro H1 H2
  icombine H1 H2 gives %h
  iframe H1
  ipureintro
  exact (AuthMra.both_dfrac_valid.mp h).2

end Ghost


/-! ## The invariants -/

/-- How the lock invariant keeps `next` when `n` is the last ticket taken: its part `own next n`
(of rank at most one), which opens to the whole points-to for the two atomic steps on `next`,
`faa` inside the lock invariant and `free` after the lock is deleted. `NextCell.pointsTo` is the
points-to; `TicketLockMono` keeps half of it beside a mono cell. -/
structure NextCell (GF : WorldSig) {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
    [FairChoices Idx] where
  /-- The lock invariant's part of `next ↦ n`. -/
  own : Loc → Int → IProp GF
  own_hasRank (next : Loc) (n : Int) : HasRank (own next n) (Rank.succ Rank.zero)
  faa (E : CoPset) (next : Loc) (n : Int) : ↑ticketLockN ⊆ E →
    own next n ⊢ |={E \ ↑invN, ∅}=>m next ↦ some (vz n) ∗
      (next ↦ some (vz (n + 1)) -∗ |={∅, E \ ↑invN}=>m own next (n + 1))
  free (E : CoPset) (next : Loc) (n : Int) : ↑ticketLockN ⊆ E →
    own next n ⊢ |={E, ∅}=>m next ↦ some (vz n) ∗
      (next ↦ (none : Option Val) -∗ |={∅, E}=>m True)

attribute [instance] NextCell.own_hasRank

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF]
  [FairChoices Idx]

/-- The fractions of `curr`: a quarter in the lock invariant, three quarters with the holder. -/
abbrev q14 : Qp := Qp.quarter
abbrev q34 : Qp := Qp.threeQuarters

omit [TicketLockG GF] in
/-- The lock invariant keeps `next ↦ n`. -/
abbrev NextCell.pointsTo : NextCell GF where
  own next n := next ↦ some (vz n)
  own_hasRank _ _ := HasRank.mono (Rank.zero_le _)
  faa E _ _ _ := by
    iintro H
    imod fupd_mask_subseteq (E₁ := E \ ↑invN) Std.LawfulSet.empty_subset with Hclose
    imodintro
    iframe H
    iintro H
    imod Hclose
    imodintro
    iexact H
  free E _ _ _ := by
    iintro H
    imod fupd_mask_subseteq (E₁ := E) Std.LawfulSet.empty_subset with Hclose
    imodintro
    iframe H
    iintro -
    imod Hclose
    imodintro
    ipureintro
    trivial

/-- The holder's part of `curr` after its release, and the lock's resource: what the holder's
`finallyI` promises. -/
abbrev released (curr : Loc) (c : Int) (R : IProp GF) : IProp GF :=
  iprop(curr ↦{.own q34} some (vz (c + 1)) ∗ R)

/-- The lock token's invariant: nobody holds the lock (the full ghost variable), or the holder of
ticket `c + 1` (half of the variable) with its part of `curr` and its unlock obligation `κ`, to
be incremented eventually. -/
def lockTokenInv (γo γk : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  iprop(∃ c : Int, (γk ↪VAR c) ∨
    (∃ κ : OblId, (γk ↪VAR{.own (1 : Qp).half} c) ∗ curr ↦{.own q34} some (vz c) ∗
      (γo ↪◯MAP[c + 1]{.discard} some κ) ∗
        finallyI eventuallyN κ (1 : Qp).half (released curr c R)))

instance lockTokenInv_hasRank (γo γk : GName) (curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (lockTokenInv γo γk curr R) (Rank.succ r) := by
  unfold lockTokenInv; infer_instance

/-- The state of ticket `t` when `c` is served and `n` was taken last: finished (with its unlock
obligation discharged), the next one, or waiting in its container `g` at layer `ℓ`. -/
def ticketSt (γt γo γc : GName) (c n t : Int) : IProp GF :=
  iprop((∃ κ : OblId, ⌜0 ≤ t ∧ t ≤ c⌝ ∗ (γt ↪◯MAP[t]{.discard} (none : TicketInfo)) ∗
      (γo ↪◯MAP[t]{.discard} some κ) ∗ Obl.discharged κ) ∨
    ⌜t = c + 1⌝ ∨
    (∃ (g : OblId) (ℓ : Layer) (μ : Measure), ⌜c + 1 < t ∧ t ≤ n⌝ ∗
      (γt ↪◯MAP[t]{.own (1 : Qp).half} (some (g, ℓ, μ) : TicketInfo)) ∗
      (γo ↪◯MAP[t] (none : Option OblId)) ∗ layerLb γc ℓ ∗ oblKids g ∅ ∗ Wit.layer g ℓ))

instance ticketSt_hasRank (γt γo γc : GName) (c n t : Int) :
    HasRank (ticketSt (GF := GF) γt γo γc c n t) Rank.zero := by
  unfold ticketSt; infer_instance

/-- The next owner, not yet aware of its turn: its container `g` holds the unlock obligation `κ`
that the releasing thread allocated, with fuel `μ`, and the lock's resources. -/
def nextOwner (γt : GName) (curr : Loc) (R : IProp GF) {r : GF.I} [HasRank R r] (c : Int)
    (ℓ : Layer) (κ : OblId) : IProp GF :=
  iprop(∃ (g : OblId) (μ : Measure),
    (γt ↪◯MAP[c + 1]{.own (1 : Qp).half} (some (g, ℓ, μ) : TicketInfo)) ∗
    finallyI eventuallyN κ (1 : Qp).half (released curr c R) ∗ oblKids g {κ} ∗ oblKids κ ∅ ∗
    Obl.fuel κ ℓ μ ∗ curr ↦{.own q34} some (vz c) ∗ R)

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

/-- The lock token of the holder of the unlock obligation `κu` (sealed). -/
@[irreducible]
def lockToken (γ : TicketLockName) (κu : OblId) : IProp GF :=
  iprop(∃ c : Int, (γ.γk ↪VAR{.own (1 : Qp).half} c) ∗
    (γ.γt ↪◯MAP[c + 1]{.discard} (none : TicketInfo)) ∗ (γ.γo ↪◯MAP[c + 1]{.discard} some κu))

omit [InvGS GF] [ModelGS Idx GF] [HeapGS GF] in
theorem lockToken_unfold (γ : TicketLockName) (κu : OblId) :
    lockToken (GF := GF) γ κu = iprop(∃ c : Int, (γ.γk ↪VAR{.own (1 : Qp).half} c) ∗
      (γ.γt ↪◯MAP[c + 1]{.discard} (none : TicketInfo)) ∗
      (γ.γo ↪◯MAP[c + 1]{.discard} some κu)) := by
  unfold lockToken; rfl

omit [ModelGS Idx GF] [HeapGS GF] in
instance lockToken_hasRank (γ : TicketLockName) (κu : OblId) :
    HasRank (lockToken (GF := GF) γ κu) Rank.zero := by
  rw [lockToken_unfold]; infer_instance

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

/-! ### The tickets when the lock changes -/

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- Ticket `t ≤ c` has been served: its unlock obligation `κ` is discharged. -/
theorem ticketSt_served (γt γo γc : GName) {c n t : Int} (κ : OblId) (h : 0 ≤ t ∧ t ≤ c) :
    (γt ↪◯MAP[t]{.discard} (none : TicketInfo)) ⊢@{IProp GF}
      (γo ↪◯MAP[t]{.discard} some κ) -∗ Obl.discharged κ -∗ ticketSt γt γo γc c n t := by
  iintro #Ht #Ho #D
  unfold ticketSt
  ileft
  iexists κ
  iframe Ht Ho D
  ipureintro
  exact h

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- Ticket `c + 1` holds the lock or is about to. -/
theorem ticketSt_next (γt γo γc : GName) (c n : Int) :
    ⊢@{IProp GF} ticketSt γt γo γc c n (c + 1) := by
  unfold ticketSt
  iright
  ileft
  ipureintro
  rfl

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- Ticket `t` waits in the container `g` at layer `ℓ`. -/
theorem ticketSt_queued (γt γo γc : GName) {c n t : Int} (g : OblId) (ℓ : Layer) (μ : Measure)
    (h : c + 1 < t ∧ t ≤ n) :
    (γt ↪◯MAP[t]{.own (1 : Qp).half} (some (g, ℓ, μ) : TicketInfo)) ⊢@{IProp GF}
      (γo ↪◯MAP[t] (none : Option OblId)) -∗ layerLb γc ℓ -∗ oblKids g ∅ -∗ Wit.layer g ℓ -∗
      ticketSt γt γo γc c n t := by
  iintro Ht Ho #L K #W
  unfold ticketSt
  iright
  iright
  iexists g, ℓ, μ
  iframe Ht Ho L K W
  ipureintro
  exact h

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- A new ticket taken: the bound `n` grows. -/
theorem ticketSt_mono_n (γt γo γc : GName) {c n n' : Int} (t : Int) (h : n ≤ n') :
    ticketSt (GF := GF) γt γo γc c n t ⊢ ticketSt γt γo γc c n' t := by
  unfold ticketSt
  iintro (H | H | ⟨%g, %ℓ, %μ, %ht, H⟩)
  · ileft
    iexact H
  · iright
    ileft
    iexact H
  · iright
    iright
    iexists g, ℓ, μ
    iframe H
    ipureintro
    omega

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- The ticket `c + 1` is served (its unlock obligation `κu` is discharged): every ticket but
`c + 2` keeps its state for `c + 1`. -/
theorem ticketSt_release (γt γo γc : GName) {c n : Int} (κu : OblId) (t : Int) (hc : 0 ≤ c)
    (ht : t ≠ c + 1 + 1) :
    (γt ↪◯MAP[c + 1]{.discard} (none : TicketInfo)) ⊢@{IProp GF}
      (γo ↪◯MAP[c + 1]{.discard} some κu) -∗ Obl.discharged κu -∗
      ticketSt γt γo γc c n t -∗ ticketSt γt γo γc (c + 1) n t := by
  unfold ticketSt
  iintro #Ht #Ho #Hd (⟨%κ, %h, H⟩ | %h | ⟨%g, %ℓ, %μ, %h, H⟩)
  · ileft
    iexists κ
    iframe H
    ipureintro
    omega
  · subst h
    ileft
    iexists κu
    iframe Ht Ho Hd
    ipureintro
    omega
  · iright
    iright
    iexists g, ℓ, μ
    iframe H
    ipureintro
    omega

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- A ticket waiting with its half of the ticket map is not served: `c + 1 ≤ t`. -/
theorem ticketSt_waiting (γt γo γc : GName) (c n t : Int) (x : OblId × Layer × Measure) :
    ticketSt (GF := GF) γt γo γc c n t ⊢
      (γt ↪◯MAP[t]{.own (1 : Qp).half} (some x : TicketInfo)) -∗
      ⌜c + 1 ≤ t⌝ ∗ ticketSt γt γo γc c n t ∗
        (γt ↪◯MAP[t]{.own (1 : Qp).half} (some x : TicketInfo)) := by
  iintro Ht H
  unfold ticketSt
  icases Ht with (⟨%κ, %h, #H1, #H2, #H3⟩ | %h | ⟨%g, %ℓ, %μ, %h, Ht⟩)
  · ihave %h' := ghost_map_elem_agree _ _ _ _ (none : TicketInfo) (some x) $$ [H]
    · iframe H1 H
    simp at h'
  · iframe H
    isplitr
    · ipureintro
      omega
    iright
    ileft
    ipureintro
    exact h
  · iframe H
    isplitr
    · ipureintro
      omega
    iright
    iright
    iexists g, ℓ, μ
    iframe Ht
    ipureintro
    exact h

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- A ticket with a recorded unlock obligation is served, or the next one: `t ≤ c + 1`. -/
theorem ticketSt_obl (γt γo γc : GName) (c n t : Int) (κ : OblId) :
    ticketSt (GF := GF) γt γo γc c n t ⊢ (γo ↪◯MAP[t]{.discard} some κ) -∗
      ⌜t ≤ c + 1⌝ ∗ ticketSt γt γo γc c n t := by
  iintro Ht #H
  unfold ticketSt
  icases Ht with (⟨%κ', %h, Ht⟩ | %h | ⟨%g, %ℓ, %μ, %h, H1, H2, Ht⟩)
  · isplitr
    · ipureintro
      omega
    ileft
    iexists κ'
    iframe Ht
    ipureintro
    exact h
  · isplitr
    · ipureintro
      omega
    iright
    ileft
    ipureintro
    exact h
  · ihave %h' := ghost_map_elem_agree _ _ _ _ (none : Option OblId) (some κ) $$ [H2]
    · iframe H2 H
    simp at h'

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

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- A new ticket `n + 1` in the map. -/
theorem tickets_insert (γt γo γc : GName) {c n : Int} (tickets : TMap TicketInfo)
    (v : TicketInfo) (h : get? tickets (n + 1) = none) :
    ([∗map] t ↦ _x ∈ tickets, ticketSt (GF := GF) γt γo γc c n t) ⊢
      ticketSt γt γo γc c (n + 1) (n + 1) -∗
      [∗map] t ↦ _x ∈ insert tickets (n + 1) v, ticketSt γt γo γc c (n + 1) t := by
  iintro HM Ht
  iapply (BigSepM.bigSepM_insert h).mpr
  iframe Ht
  iapply BigSepM.bigSepM_mono (fun _ => ticketSt_mono_n γt γo γc _ (by omega)) $$ HM

/-- The domain conditions after taking the ticket `n + 1`. -/
theorem dom_insert_succ {V : Type _} {m : TMap V} {n : Int}
    (h : ∀ t, (get? m t).isSome ↔ 0 ≤ t ∧ t ≤ n) (hn : 0 ≤ n) (v : V) :
    get? m (n + 1) = none ∧ ∀ t, (get? (insert m (n + 1) v) t).isSome ↔ 0 ≤ t ∧ t ≤ n + 1 := by
  refine ⟨?_, fun t => ?_⟩
  · have := h (n + 1)
    cases hm : get? m (n + 1) with
    | none => rfl
    | some _ => simp [hm] at this; omega
  · rw [LawfulPartialMap.get?_insert_isSome, h t]
    omega

/-- The domain conditions after updating a ticket. -/
theorem dom_insert_same {V : Type _} {m : TMap V} {n k : Int}
    (h : ∀ t, (get? m t).isSome ↔ 0 ≤ t ∧ t ≤ n) (hk : 0 ≤ k ∧ k ≤ n) (v : V) :
    ∀ t, (get? (insert m k v) t).isSome ↔ 0 ≤ t ∧ t ≤ n := by
  intro t
  rw [LawfulPartialMap.get?_insert_isSome, h t]
  omega

omit [InvGS GF] [HeapGS GF] [FairChoices Idx] in
/-- The states of the tickets do not depend on the values of the ticket map. -/
theorem tickets_update (γt γo γc : GName) {c n : Int} {tickets : TMap TicketInfo} {k : Int}
    {x : TicketInfo} (hk : get? tickets k = some x) (v : TicketInfo) :
    ([∗map] t ↦ _x ∈ tickets, ticketSt (GF := GF) γt γo γc c n t) ⊢
      [∗map] t ↦ _x ∈ insert tickets k v, ticketSt γt γo γc c n t := by
  iintro HM
  icases BigSepM.bigSepM_insert_acc hk $$ HM with ⟨Ht, HM⟩
  iapply HM $$ %v Ht

end Invariant

end Lantana.HeapLang.Examples.TicketLock
