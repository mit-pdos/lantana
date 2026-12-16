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

/-! # A ticket lock that can be deleted

The ticket lock of §7.1 of the paper. The lock is the pair `(next, curr)` of the next ticket and the
ticket served; `acquire` takes a ticket with `faa` and spins until `curr` reaches it, `release`
increments `curr`, and `delete` increments `curr` and frees both cells. The releasing thread
allocates the unlock obligation of the next ticket. A lock that cannot be deleted
(`isFairLockAlive`) makes release progress at the level of traces.

## Ghost state

* `γt`: the ticket map `Int → Option (OblId × Layer × Measure)` (a waiting ticket's container,
  its layer and the measure of the unlock obligation it will get; `none` once served), a
  `GhostMapG`.
* `γo`: the map `Int → Option OblId` of unlock obligations (`GhostMapG`, persistent elements).
* `γk`: the lock token's ghost variable (`GhostVarG GF Int`).
* `γc`: the layer of the lock, an `AuthMra` on layers (`γ ↪LOCK_CF{dq} ℓ`, lower bounds
  `layerLb`), which synchronizes the layers of the waiting containers.
* `γa`: the alive token (`GhostVarG GF Unit`): the full one deletes the lock.

## The invariants

`lockInvAlive` keeps `next ↦ n`, a quarter of `curr ↦ c`, the authoritative maps with their domains
`[0, n]` (two domain conditions), the state `ticketSt` of each ticket (a `[∗map]` over the ticket
map, whose values it ignores) and the holder's part `holderSt`: free (`c = n`, three quarters of
`curr` and `R`), or ticket `c + 1` is the holder or about to be (`nextOwner`), with half of the
`finallyI` of its unlock obligation. The lock token's invariant `lockTokenInv` holds the holder's
part of `curr` and the other half of the `finallyI`. The resource `R` has any rank `r`
(`HasRank R r`); the invariants have rank `succ r`, `isFairLock` has rank `succ (succ r)`.

## Specifications

The specifications (thread `i`, mask `E ⊇ ↑N`, `∃ μ` in front): `init_spec` (measure `10`),
`acquire_spec` (`20 + ((50 + 50 * ▽) * ℵ + 50 * ▽)` at layer `ℓ.succ`), `release_spec` (`10`),
`delete_spec` (`20`). `acquire` is split into `acquire_end` (the unlock obligation moves up from
the container, which is discharged, and the lock token is taken), `acquire_mine` (the loop when
the ticket is served), and the loop `acquire_loop` (outer induction on the number `ν` of tickets
ahead, `embedFuels`) with `acquire_loop_inner` (witness induction on the holder's unlock
obligation, `Wit.fuels`); the induction hypotheses are Lean-level statements (`AcqLoopSpec`)
applied with explicit arguments. The waiter renews its container at every iteration in which the
holder has not acquired.

## Guarantees and traces

`guar_isFairLock`, `guar_isFairLockAlive` (with `IntoGuarAt` instances) and
`isFairLock_register_alive`. The guarantees keep the trace content of the invariants (`next`,
`curr` and the holder's `finallyI`) and drop the ghost conjuncts. At the level of traces:
`lockInvAliveTrSpec_releaseProgress`, `aliveFairLock_releaseProgress`, and
`releaseProgress_starvationFree` (with `next` monotone, which the guarantee does not record).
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

section GhostVarHalves
variable {A : Type} [GhostVarG GF A]

omit [TicketLockG GF] in
/-- A ghost variable is two halves. -/
theorem ghostVar_halves (γ : GName) (a : A) :
    (γ ↪VAR a) ⊢@{IProp GF} (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) := by
  have h : ⊢@{IProp GF} _ := ghost_var_split γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  iintro H
  iapply h $$ H

omit [TicketLockG GF] in
/-- Two halves of a ghost variable agree, and make the whole. -/
theorem ghostVar_combine_halves (γ : GName) (a b : A) :
    (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} b) ⊢@{IProp GF}
      (γ ↪VAR a) ∗ ⌜a = b⌝ := by
  iintro ⟨H1, H2⟩
  ihave %h := ghost_var_agree γ a _ b _ $$ H1 H2
  subst h
  icombine H1 H2 as H
  iframe H
  ipureintro
  rfl

omit [TicketLockG GF] in
/-- A half and a whole of a ghost variable are incompatible. -/
theorem ghostVar_half_whole_false (γ : GName) (a b : A) :
    (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR b) ⊢@{IProp GF} False := by
  iintro ⟨H1, H2⟩
  ihave %⟨h, -⟩ := ghost_var_valid_2 γ a _ b _ $$ H1 H2
  have := DFrac.valid_op_own h
  simp at this

end GhostVarHalves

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
  ihave %⟨h, -⟩ := ghost_var_valid_2 _ _ _ _ _ $$ H1 H2
  exact absurd (DFrac.valid_op_own h) (by simp)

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
    alwaysIAs (Expr := Exp) (State := State) invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R)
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

/-! ## Specifications

Specs hide implementation details such as the number of steps, so that they survive changes of
the fuel: a function that terminates without witness induction has layer `0` and an
`∃ μ` in front of its spec. -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF]
  [FairChoices Idx]

omit [InvGS GF] [ModelGS Idx GF] [TicketLockG GF] in
/-- A points-to is a quarter and three quarters. -/
theorem pointsTo_quarters (l : Loc) (v : Option Val) :
    l ↦ v ⊣⊢@{IProp GF} l ↦{.own q14} v ∗ l ↦{.own q34} v := by
  have h := (inferInstance : Fractional fun q => (l ↦{.own q} v : IProp GF)).fractional
    q14 q34
  rw [Qp.quarter_add_threeQuarters] at h
  exact h

/-- `init`, for a lock that keeps `next` by any `X`: the caller gets `next ↦ 0` and gives
`X.own next 0` to make the lock. -/
theorem init_spec_with : ∃ μ : Measure, ∀ (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (E : CoPset) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) }}}
        hl(v(&init) #()) @ i; E
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(&tl) ∗
        thCarriers i G ∗ (γ ↪LOCK_AL) ∗ (γ ↪LOCK_CF ℓ) ∗ ∃ next : Loc, next ↦ some (vz 0) ∗
        (∀ (X : NextCell GF) (E₁ : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          X.own next 0 -∗ R -∗ |={E₁}=>m isFairLockWith X tl γ R) }}} := by
  refine ⟨10, fun ℓ i G E C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  unfold init
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(ref(#0)) HT
  icases Obl.fuels_add 1 8 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %curr ⟨HT, ⟨HG, -⟩, Hcurr, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_bind hl(ref(#0)) HT
  icases Obl.fuels_add 1 7 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %next ⟨HT, ⟨HG, -⟩, Hnext, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  imod Obl.new_discharged E ℓ with ⟨%κu, #Dk, -⟩
  imod ghost_map_alloc (K := Int) (V := TicketInfo) (H := TMap)
    ({[0 := none]} : TMap TicketInfo) with ⟨%γt, Ht, Hte⟩
  ihave Hte := BigSepM.bigSepM_singleton.mp $$ Hte
  imod ghost_map_elem_persist $$ Hte with #Hte
  imod ghost_map_alloc (K := Int) (V := Option OblId) (H := TMap)
    ({[0 := some κu]} : TMap (Option OblId)) with ⟨%γo, Ho, Hoe⟩
  ihave Hoe := BigSepM.bigSepM_singleton.mp $$ Hoe
  imod ghost_map_elem_persist $$ Hoe with #Hoe
  imod ghost_var_alloc () with ⟨%γa, Ha⟩
  imod ghost_var_alloc (0 : Int) with ⟨%γk, Hk⟩
  imod iOwn_alloc (E := TicketLockG.configG) (●AM[(· ≤ ·)] ℓ) AuthMra.auth_valid with ⟨%γc, Hc⟩
  icases (pointsTo_quarters curr _).mp $$ Hcurr with ⟨Hcurr, Hcurr34⟩
  iapply lwp_value'
  iapply HΦ $$ %(vLock next curr) %⟨γt, γo, γk, γc, γa⟩
  iframe HT HG
  isplitl [Ha]
  · unfold ownAlive
    iexact Ha
  isplitl [Hc]
  · unfold ownLayer
    iexact Hc
  iexists next
  iframe Hnext
  iintro %X %E₁ %R %r %hR Hnext HR
  imod alwaysI_alloc (E := E₁) (N := invN) (P := lockInv X γt γo γc γa next curr R) $$
    [Hnext Hcurr Hcurr34 Ht Ho HR] with #HI
  · unfold lockInv lockInvAlive
    iright
    iexists 0, 0, ({[0 := none]} : TMap TicketInfo), ({[0 := some κu]} : TMap (Option OblId))
    iframe Hnext Hcurr Ht Ho
    isplitr
    · ipureintro
      refine ⟨fun t => ?_, fun t => ?_, by omega, by omega⟩ <;>
        · rw [LawfulPartialMap.get?_singleton]
          grind
    isplitl []
    · iapply BigSepM.bigSepM_singleton.mpr
      unfold ticketSt
      ileft
      iexists κu
      iframe Hte Hoe Dk
      ipureintro
      omega
    · unfold holderSt
      ileft
      iframe Hcurr34 HR
      ipureintro
      rfl
  imod alwaysI_alloc (E := E₁) (N := tokenN) (P := lockTokenInv γo γk curr R) $$ [Hk] with #HK
  · unfold lockTokenInv
    iexists 0
    ileft
    iexact Hk
  imodintro
  unfold isFairLockWith
  iexists next, curr
  isplitr
  · ipureintro
    rfl
  iframe HI HK

theorem init_spec : ∃ μ : Measure, ∀ (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (E : CoPset) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) }}}
        hl(v(&init) #()) @ i; E
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(&tl) ∗
        thCarriers i G ∗ (γ ↪LOCK_AL) ∗ (γ ↪LOCK_CF ℓ) ∗
        (∀ (E₁ : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E₁}=>m isFairLock tl γ R) }}} := by
  obtain ⟨μ, h⟩ := init_spec_with (GF := GF)
  refine ⟨μ, fun ℓ i G E C => ?_⟩
  iintro %Φ !> Hpre HΦ
  iapply h ℓ i G E C $$ Hpre
  iintro %tl %γ ⟨HT, HG, AL, CF, %next, Hnext, Hmk⟩
  iapply HΦ $$ %tl %γ
  iframe HT HG AL CF
  iintro %E₁ %R %r %hR HR
  unfold isFairLock
  iapply Hmk $$ %NextCell.pointsTo %E₁ %R %r %hR Hnext HR

/-- The holder of ticket `c + 1` exchanges its half of the token's ghost variable for its part
of `curr` and its half of the `finallyI` on its unlock obligation `κu`. -/
theorem lockToken_exchange (E : CoPset) (hE : ↑ticketLockN ⊆ E) (γ : TicketLockName) (curr : Loc)
    (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId) (c : Int) :
    alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) ⊢
      (γ.γk ↪VAR{.own (1 : Qp).half} c) -∗ (γ.γo ↪◯MAP[c + 1]{.discard} some κu) -∗
      |={E}=> curr ↦{.own q34} some (vz c) ∗
        finallyI eventuallyN κu (1 : Qp).half (released curr c R) := by
  iintro #ITK GV #GMEo
  ihave Hacc := alwaysI_acc (E := E) (N := tokenN) (P := lockTokenInv γ.γo γ.γk curr R)
    (tokenN_subset hE) $$ ITK
  imod Hacc with ⟨H, Hclose⟩
  iunfold lockTokenInv at H
  icases H with ⟨%c', (TK | ⟨%κ, GV0, PtrCurr0, #GMEo0, GEku⟩)⟩
  · iexfalso
    iapply ghostVar_half_whole_false $$ [GV TK]
    iframe
  ihave %h := ghost_var_agree _ _ _ _ _ $$ GV0 GV
  subst h
  ihave %h := ghost_map_elem_agree _ _ _ _ (some κu) (some κ) $$ [GMEo GMEo0]
  · iframe GMEo GMEo0
  cases h
  icases ghostVar_combine_halves _ _ _ $$ [GV0 GV] with ⟨GV, -⟩
  · iframe
  imod Hclose $$ [GV] with -
  · iunfold lockTokenInv
    iexists c'
    ileft
    iexact GV
  imodintro
  iframe

theorem release_spec_with : ∃ μ : Measure, ∀ (X : NextCell GF) (i : ThreadId) (G : OblIds)
    (tl : Val) (γ : TicketLockName) (dq : DFrac) (R : IProp GF) {r : GF.I} [HasRank R r]
    (κu : OblId) (E : CoPset) (_ : ↑ticketLockN ⊆ E) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken γ κu ∗ R ∗
          (γ ↪LOCK_AL{dq}) ∗ isFairLockWith X tl γ R }}}
        hl(v(&release) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ (γ ↪LOCK_AL{dq}) }}} := by
  refine ⟨10, ?_⟩
  intro X i G tl γ dq R r _ κu E hE C
  iintro %Φ !> ⟨HT, HK, HG, HF, %hκu, Kku, LT, HR, AL, #IFL⟩ HΦ
  ihave HF := Obl.fuels_init G 10 0 $$ HF
  rw [lockToken_unfold]
  icases LT with ⟨%c, GV, #GMEtku, #GMEo⟩
  unfold isFairLockWith
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold release
  lwp_step HT HG HF
  -- Exchange the token.
  imod lockToken_exchange E hE γ curr R κu c $$ ITK GV GMEo with ⟨PtrCurr0, GEku⟩
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  icases Obl.fuels_add 1 5 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  -- The store, in the lock invariant.
  ihave Hacc := alwaysI_acc (E := E) (N := invN)
    (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) (invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockInv at H
  icases H with (Hdel | H)
  · iexfalso
    iapply ownAlive_full_false $$ AL Hdel
  iunfold lockInvAlive at H
  icases H with ⟨%n, %c', %tickets, %obls, Next, PtrCurr, GMAt, GMAo, %⟨Domt, Domo, hc0, hcn⟩,
    HMt, Hc⟩
  ihave %h := pointsTo_agree (l := curr) $$ [PtrCurr PtrCurr0]
  · iframe
  obtain rfl : c = c' := by simpa [vz] using h.symm
  ihave PtrCurr := (pointsTo_quarters curr _).mpr $$ [PtrCurr PtrCurr0]
  · iframe
  ihave %hlt := ghost_map_lookup $$ GMAt GMEtku
  have hc1 := (Domt (c + 1)).mp (by simp [hlt])
  iunfold holderSt at Hc
  icases Hc with (⟨%hcn', -⟩ | ⟨%hcn', %ℓ0, %κ, #CFl, #Wl, #GMEo1, HE, -⟩)
  · iexfalso
    ipureintro
    omega
  ihave %h := ghost_map_elem_agree _ _ _ _ (some κu) (some κ) $$ [GMEo GMEo1]
  · iframe GMEo GMEo1
  cases h
  iunfold finallyI at GEku HE
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ GEku HE
  ihave HU := untilI_discharge (E := E \ ↑invN) (eventuallyN_subset hE) $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU with ⟨-, Hdis⟩
  icases Obl.fuels_add 1 3 G $$ HF with ⟨HF1, -⟩
  iapply lwp_store (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr⟩
  icases (pointsTo_quarters curr _).mp $$ PtrCurr with ⟨PtrCurr, PtrCurr34⟩
  imod Hdis $$ %(Parent.thread i) %G %hκu HK Kku [PtrCurr34 HR] %_ with H
  · isplitl [PtrCurr34]
    · iexact PtrCurr34
    · iexact HR
  imod H with ⟨⟨PtrCurr34, HR⟩, HK, #Dku⟩
  imod Th.carriers_erase_discharged _ i G κu $$ HG Dku with HG
  imodintro
  by_cases hn : n = c + 1
  · -- No waiting thread.
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt PtrCurr34 HR] with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists n, c + 1, tickets, obls
      iframe Next GMAt GMAo
      isplitl [PtrCurr]
      · iexact PtrCurr
      isplitr
      · ipureintro
        exact ⟨Domt, Domo, by omega, by omega⟩
      isplitl [HMt]
      · iapply BigSepM.bigSepM_impl $$ HMt
        imodintro
        iintro %t %v %hv H
        have ht : t ≠ c + 1 + 1 := by
          have := (Domt t).mp (by simp [hv])
          omega
        iapply ticketSt_release γ.γt γ.γo γ.γc κu t hc0 ht $$ GMEtku GMEo Dku H
      · iunfold holderSt
        ileft
        isplitr
        · ipureintro
          omega
        isplitl [PtrCurr34]
        · iexact PtrCurr34
        · iexact HR
    imodintro
    iapply HΦ
    iframe
  · -- A waiting thread: allocate its unlock obligation, in its container.
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((Domt (c + 1 + 1)).mpr ⟨by omega, by omega⟩)
    icases (BigSepM.bigSepM_delete hv).mp $$ HMt with ⟨Ht2, HMt⟩
    iunfold ticketSt at Ht2
    icases Ht2 with (⟨%κ', %h, -⟩ | %h | ⟨%g, %ℓ1, %μ, %h, GMEt1, GMEo2, #CFl1, Gg1, #Wg1⟩)
    · iexfalso
      ipureintro
      omega
    · iexfalso
      ipureintro
      omega
    imod untilI_alloc (E := E \ ↑invN) (.obl g) ∅ ∅ ℓ1 μ $$ [] Gg1 [] with
      ⟨%κu1, -, Gg1, -, Kku1, OGF1, #Wlku1, ALLOC⟩
    · iapply Par.le_obl g Ordinals.Ordinal.le_rfl $$ Wg1
    · iempintro
    imod ALLOC $$ %(E \ ↑invN) %eventuallyN %iprop(True) %(released curr (c + 1) R) %_ %_ %_
      %inferInstance %inferInstance %inferInstance [] with HU1
    · ipureintro
      trivial
    icases untilI_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
      (Qp.half_add_half 1).symm $$ HU1 with ⟨HU1, HU2⟩
    imod ghost_map_update (some κu1) $$ GMAo GMEo2 with ⟨GMAo, GMEo2⟩
    imod ghost_map_elem_persist $$ GMEo2 with #GMEo2
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt PtrCurr34 HR GMEt1 HU1 HU2 Gg1 Kku1 OGF1]
      with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists n, c + 1, tickets, (insert obls (c + 1 + 1) (some κu1))
      iframe Next GMAt GMAo
      isplitl [PtrCurr]
      · iexact PtrCurr
      isplitr
      · ipureintro
        refine ⟨Domt, fun t => ?_, by omega, by omega⟩
        rw [LawfulPartialMap.get?_insert_isSome, Domo t]
        omega
      isplitl [HMt]
      · iapply (BigSepM.bigSepM_delete hv).mpr
        isplitr
        · iunfold ticketSt
          iright
          ileft
          ipureintro
          rfl
        iapply BigSepM.bigSepM_impl $$ HMt
        imodintro
        iintro %t %v' %hv' H
        have ht : t ≠ c + 1 + 1 := by
          intro h
          subst h
          simp [LawfulPartialMap.get?_delete] at hv'
        iapply ticketSt_release γ.γt γ.γo γ.γc κu t hc0 ht $$ GMEtku GMEo Dku H
      · iunfold holderSt
        iright
        isplitr
        · ipureintro
          omega
        iexists ℓ1, κu1
        iunfold finallyI
        iframe CFl1 Wlku1 GMEo2 HU2
        ileft
        iunfold nextOwner
        iexists g, μ
        iunfold finallyI
        iframe GMEt1 HU1 Kku1 OGF1 HR
        isplitl [Gg1]
        · iapply Par.kids_congr _ $$ Gg1
          intro z
          simp
        · iexact PtrCurr34
    imodintro
    iapply HΦ
    iframe

theorem release_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId)
    (E : CoPset) (_ : ↑ticketLockN ⊆ E) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken γ κu ∗ R ∗
          (γ ↪LOCK_AL{dq}) ∗ isFairLock tl γ R }}}
        hl(v(&release) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ (γ ↪LOCK_AL{dq}) }}} :=
  release_spec_with.imp fun _ h => h .pointsTo

theorem delete_spec_with : ∃ μ : Measure, ∀ (X : NextCell GF) (i : ThreadId) (G : OblIds)
    (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId)
    (E : CoPset) (_ : ↑ticketLockN ⊆ E) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&delete) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken γ κu ∗ R ∗
          (γ ↪LOCK_AL) ∗ isFairLockWith X tl γ R }}}
        hl(v(&delete) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ R }}} := by
  refine ⟨20, ?_⟩
  intro X i G tl γ R r _ κu E hE C
  iintro %Φ !> ⟨HT, HK, HG, HF, %hκu, Kku, LT, HR, AL, #IFL⟩ HΦ
  ihave HF := Obl.fuels_init G 20 0 $$ HF
  rw [lockToken_unfold]
  icases LT with ⟨%c, GV, #GMEtku, #GMEo⟩
  unfold isFairLockWith
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold delete
  lwp_step HT HG HF
  -- Exchange the token.
  imod lockToken_exchange E hE γ curr R κu c $$ ITK GV GMEo with ⟨PtrCurr0, GEku⟩
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  icases Obl.fuels_add 1 12 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  -- The store, in the lock invariant.
  lwp_bind hl(#curr ← #((c + 1 : Int))) HT
  ihave Hacc := alwaysI_acc (E := E) (N := invN)
    (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) (invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockInv at H
  icases H with (Hdel | H)
  · iexfalso
    iapply ownAlive_full_false $$ AL Hdel
  iunfold lockInvAlive at H
  icases H with ⟨%n, %c', %tickets, %obls, Next, PtrCurr, GMAt, GMAo, %⟨Domt, Domo, hc0, hcn⟩,
    HMt, Hc⟩
  ihave %h := pointsTo_agree (l := curr) $$ [PtrCurr PtrCurr0]
  · iframe
  obtain rfl : c = c' := by simpa [vz] using h.symm
  ihave PtrCurr := (pointsTo_quarters curr _).mpr $$ [PtrCurr PtrCurr0]
  · iframe
  ihave %hlt := ghost_map_lookup $$ GMAt GMEtku
  have hc1 := (Domt (c + 1)).mp (by simp [hlt])
  iunfold holderSt at Hc
  icases Hc with (⟨%hcn', -⟩ | ⟨%hcn', %ℓ0, %κ, #CFl, #Wl, #GMEo1, HE, -⟩)
  · iexfalso
    ipureintro
    omega
  ihave %h := ghost_map_elem_agree _ _ _ _ (some κu) (some κ) $$ [GMEo GMEo1]
  · iframe GMEo GMEo1
  cases h
  iunfold finallyI at GEku HE
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ GEku HE
  ihave HU := untilI_discharge (E := E \ ↑invN) (eventuallyN_subset hE) $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU with ⟨-, Hdis⟩
  icases Obl.fuels_add 1 10 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_store (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr⟩
  icases (pointsTo_quarters curr _).mp $$ PtrCurr with ⟨PtrCurr, PtrCurr34⟩
  imod Hdis $$ %(Parent.thread i) %G %hκu HK Kku [PtrCurr34 HR] %_ with H
  · isplitl [PtrCurr34]
    · iexact PtrCurr34
    · iexact HR
  imod H with ⟨⟨PtrCurr34, HR⟩, HK, #Dku⟩
  imod Th.carriers_erase_discharged _ i G κu $$ HG Dku with HG
  imodintro
  -- The lock is deleted: the full alive token goes to the invariant.
  imod Hclose $$ [AL] with -
  · iunfold lockInv
    ileft
    unfold ownAlive
    iexact AL
  imodintro
  ihave PtrCurr := (pointsTo_quarters curr _).mpr $$ [PtrCurr PtrCurr34]
  · iframe
  ihave HF := Obl.fuels_erase κu G _ $$ HF
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(free(#next)) HT
  icases Obl.fuels_add 1 7 _ $$ HF with ⟨HF1, HF⟩
  imod X.free E next n hE $$ Next with ⟨PtrNext, CloseNext⟩
  iapply lwp_free (G := G.erase κu) (R := ∅) $$ [HT HG HF1 PtrNext]
  · iframe HT PtrNext
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrNext⟩
  imod CloseNext $$ PtrNext with -
  imodintro
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  icases Obl.fuels_add 1 4 _ $$ HF with ⟨HF1, -⟩
  iapply lwp_free (G := G.erase κu) (R := ∅) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, -⟩
  iapply HΦ
  iframe

theorem delete_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId) (E : CoPset)
    (_ : ↑ticketLockN ⊆ E) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&delete) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken γ κu ∗ R ∗
          (γ ↪LOCK_AL) ∗ isFairLock tl γ R }}}
        hl(v(&delete) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ R }}} :=
  delete_spec_with.imp fun _ h => h .pointsTo

end Specs

/-! ## Acquire -/

section Acquire
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF]
  [FairChoices Idx]

/-- The loop of `acquire`, waiting on `curr` for the ticket `my`. -/
abbrev loopV (curr : Loc) (my : Int) : Val :=
  hl_val(rec loop _ := if !#curr = #my then #() else loop #())

/-- The postcondition of `acquire`. -/
abbrev acqPost (Φ : Val → IProp GF) (i : ThreadId) (C : List ECtxItem) (G : OblIds)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (m : Measure) (R : IProp GF) :
    IProp GF :=
  iprop(∀ κu : OblId, threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗ thKids i (G.insert κu) ∗
    thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗ (γ ↪LOCK_AL{dq₁}) ∗
    (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R -∗ Φ hl_val(#()))

/-- The end of `acquire`, once `curr` holds `my`: the unlock obligation `κu` moves up from the
container `gu` to the thread, `gu` is discharged, and the lock token is taken from its
invariant. -/
theorem acquire_end (i : ThreadId) (G : OblIds) (γ : TicketLockName) (dq₁ dq₂ : DFrac)
    (ℓ : Layer) (m : Measure) (R : IProp GF) {r : GF.I} [HasRank R r] (E : CoPset)
    (hE : ↑ticketLockN ⊆ E)
    (C : List ECtxItem) (Φ : Val → IProp GF) (curr : Loc) (my : Int) (gu κu : OblId)
    (hgu : gu ∉ G) :
    ⊢ alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) -∗
      (γ.γo ↪◯MAP[my + 1]{.discard} some κu) -∗
      acqPost Φ i C G γ dq₁ dq₂ ℓ m R -∗ (γ ↪LOCK_AL{dq₁}) -∗ (γ ↪LOCK_CF{dq₂} ℓ) -∗
      thKids i (G.insert gu) -∗ thCarriers i (G.insert gu) -∗ Obl.fuels (G.insert gu) 2 -∗
      oblKids gu {κu} -∗ Obl.assigned gu 1 -∗ oblKids κu ∅ -∗ Obl.fuel κu ℓ m -∗
      curr ↦{.own q34} some (vz my) -∗ R -∗
      finallyI eventuallyN κu (1 : Qp).half (released curr my R) -∗
      threadExpr i C hl(if #my = #my then #() else v(&(loopV curr my)) #()) -∗
      lWP hl(if #my = #my then #() else v(&(loopV curr my)) #()) @ i; E {{ Φ }} := by
  iintro #ITK #GMEt #GMEo HΦ AL CF HK HG HF Kgu Agu Kk Of PtrCurr0 HR HE0 HT
  lwp_step HT HG HF
  rw [show (vz my == vz my) = true from beq_self_eq_true _]
  lwp_step HT HG HF
  -- The unlock obligation moves up to the thread; the container is discharged.
  imod Obl.move_up E (.thread i) (G.insert gu) (G.insert gu) gu {κu} κu (by simp) (by simp) $$
    HK HG Kgu with ⟨%hκu, HK, HG, Kgu⟩
  imod Obl.discharge_leaf E (.thread i) _ gu (by simp) $$ HK [Kgu] Agu with ⟨HK, #Dgu⟩
  · iapply Par.kids_congr _ $$ Kgu
    intro z
    simp
  imod Th.carriers_erase_discharged E i _ gu $$ HG Dgu with HG
  have hGκu : ∀ z, z ∈ ((G.insert gu).insert κu).erase gu ↔ z ∈ G.insert κu := by
    intro z
    simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert] at hκu ⊢
    grind
  ihave HK := Par.kids_congr hGκu $$ HK
  ihave HG := Th.carriers_congr hGκu $$ HG
  -- The lock token.
  iapply lwp_value_mupd'.mpr
  ihave Hacc := alwaysI_acc (E := E) (N := tokenN) (P := lockTokenInv γ.γo γ.γk curr R)
    (tokenN_subset hE) $$ ITK
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockTokenInv at H
  icases H with ⟨%c', (GV | ⟨%κ', -, PtrCurr1, -⟩)⟩
  rotate_left
  · iexfalso
    ihave ⟨%h, -⟩ := pointsTo_op_cmraValid $$ [PtrCurr0 PtrCurr1]
    · iframe
    exact absurd h (by simp [Valid.Valid, Op.op, DFrac.op, DFrac.valid]; grind)
  imod ghost_var_update my $$ GV with GV
  icases ghostVar_halves _ _ $$ GV with ⟨GV, GV0⟩
  imod Hclose $$ [GV0 PtrCurr0 HE0] with -
  · iunfold lockTokenInv
    iexists my
    iright
    iexists κu
    iframe GV0 PtrCurr0 HE0 GMEo
  imodintro
  iapply HΦ $$ %κu
  iframe HT HK HG Kk Of AL CF HR
  isplitr
  · ipureintro
    simp only [Std.ExtTreeSet.mem_insert] at hκu
    grind
  rw [lockToken_unfold]
  iexists my
  iframe GV GMEt GMEo

/-- The loop of `acquire` when its ticket is served and the thread has `curr`'s part. -/
theorem acquire_mine (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (m : Measure) (R : IProp GF) {r : GF.I} [HasRank R r]
    (E : CoPset) (hE : ↑ticketLockN ⊆ E)
    (C : List ECtxItem) (Φ : Val → IProp GF) (curr : Loc) (my : Int) (gu κu : OblId)
    (hgu : gu ∉ G) :
    ⊢ alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) -∗
      (γ.γo ↪◯MAP[my + 1]{.discard} some κu) -∗
      acqPost Φ i C G γ dq₁ dq₂ ℓ m R -∗ (γ ↪LOCK_AL{dq₁}) -∗ (γ ↪LOCK_CF{dq₂} ℓ) -∗
      thKids i (G.insert gu) -∗ thCarriers i (G.insert gu) -∗ Obl.fuels (G.insert gu) 4 -∗
      oblKids gu {κu} -∗ Obl.assigned gu 1 -∗ oblKids κu ∅ -∗ Obl.fuel κu ℓ m -∗
      curr ↦{.own q34} some (vz my) -∗ R -∗
      finallyI eventuallyN κu (1 : Qp).half (released curr my R) -∗
      threadExpr i C hl(v(&(loopV curr my)) #()) -∗
      lWP hl(v(&(loopV curr my)) #()) @ i; E {{ Φ }} := by
  iintro #ITK #GMEt #GMEo HΦ AL CF HK HG HF Kgu Agu Kk Of PtrCurr0 HR HE0 HT
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  icases Obl.fuels_add 1 2 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G.insert gu) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  iapply acquire_end i G γ dq₁ dq₂ ℓ m R E hE C Φ curr my gu κu hgu $$ ITK GMEt GMEo HΦ AL CF
    HK HG HF Kgu Agu Kk Of PtrCurr0 HR HE0 HT

/-- The fuels of the outer induction of the loop (on the number of tickets ahead): for each
obligation `g` of the bill of the thread, `50 + 50 * ▽` at the layer above the lock's per
ticket served. -/
abbrev embedMap (G : OblIds) (ℓ : Layer) : OblMap (Layer × Measure) :=
  ∅ ∪ (FiniteMap.ofSet (ℓ.succ, (50 + 50 * ▽ : Measure)) G : OblMap (Layer × Measure))

/-- The fuels of the inner induction of the loop (on the witness of the holder's unlock
obligation): `50` per credit of the holder's unlock obligation. -/
abbrev witMap (G : OblIds) (ℓ : Layer) : OblMap (Layer × Measure) :=
  ∅ ∪ (FiniteMap.ofSet (ℓ.succ, (50 : Measure)) G : OblMap (Layer × Measure))

omit [InvGS GF] [HeapGS GF] [TicketLockG GF] [FairChoices Idx] in
theorem bigSepM_embedMap (G : OblIds) (ℓ : Layer) :
    ([∗map] f ↦ lm ∈ embedMap G ℓ, (Obl.fuel f lm.1 lm.2 : IProp GF)) ⊣⊢
      [∗set] g ∈ G, Obl.fuel g ℓ.succ (50 + 50 * ▽) := by
  rw [embedMap, OblMap.empty_union]
  exact BigSepM.bigSepM_ofSet _ G _

omit [InvGS GF] [HeapGS GF] [TicketLockG GF] [FairChoices Idx] in
theorem bigSepM_witMap (G : OblIds) (ℓ : Layer) :
    ([∗map] f ↦ lm ∈ witMap G ℓ, (Obl.fuel f lm.1 lm.2 : IProp GF)) ⊣⊢
      [∗set] g ∈ G, Obl.fuel g ℓ.succ 50 := by
  rw [witMap, OblMap.empty_union]
  exact BigSepM.bigSepM_ofSet _ G _

/-- The loop of `acquire` for the ticket `my + 1`, `ν` tickets after the holder of ticket
`prev + 1`, whose unlock obligation is `κ` at layer `ℓ₀`. The thread waits in the container
`gu` (at the lock's layer `ℓ`); the outer induction is on `ν` (`embedFuels`), the inner one on
`κ`'s witness (`Wit.fuels`), started with the fuel `50 * ▽` of the bill `G`. -/
def AcqLoopSpec (X : NextCell GF) (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac)
    (ℓ : Layer) (m : Measure) (R : IProp GF) {r : GF.I} [HasRank R r] (E : CoPset)
    (C : List ECtxItem)
    (Φ : Val → IProp GF) (next curr : Loc) (my : Int) (ν : Nat) : Prop :=
  ∀ (prev : Int) (κ : OblId) (ℓ₀ : Layer) (gu : OblId), ν = (my - prev).toNat → prev < my →
    ℓ₀ ≤ ℓ → gu ∉ G →
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) invN
        (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) -∗
      alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      layerLb γ.γc ℓ -∗ layerLb γ.γc ℓ₀ -∗ Wit.layer κ ℓ₀ -∗
      (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) -∗ Wit.layer gu ℓ -∗
      acqPost Φ i C G γ dq₁ dq₂ ℓ m R -∗ (γ ↪LOCK_AL{dq₁}) -∗ (γ ↪LOCK_CF{dq₂} ℓ) -∗
      embedFuels Nat.lt_wfRel.wf ν (embedMap G ℓ) -∗
      ([∗set] g ∈ G, Obl.fuel g ℓ.succ (50 * ▽)) -∗ Obl.assigned gu 1 -∗
      (γ.γt ↪◯MAP[my + 1]{.own (1 : Qp).half} (some (gu, ℓ, m) : TicketInfo)) -∗
      thKids i (G.insert gu) -∗ thCarriers i (G.insert gu) -∗ Obl.fuels (G.insert gu) 4 -∗
      threadExpr i C hl(v(&(loopV curr my)) #()) -∗
      lWP hl(v(&(loopV curr my)) #()) @ i; E {{ Φ }}

/-- An iteration of the loop of `acquire`, by witness induction on the holder's unlock
obligation `κ`. -/
theorem acquire_loop_inner (X : NextCell GF) (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (m : Measure) (R : IProp GF) {r : GF.I} [HasRank R r]
    (E : CoPset) (hE : ↑ticketLockN ⊆ E)
    (C : List ECtxItem) (Φ : Val → IProp GF) (next curr : Loc) (my : Int) (ν : Nat)
    (prev : Int) (κ : OblId) (ℓ₀ : Layer) (hν : ν = (my - prev).toNat) (hprev : prev < my)
    (IH : ∀ ν' < ν, AcqLoopSpec X i G γ dq₁ dq₂ ℓ m R E C Φ next curr my ν') :
    ∀ (α : Fuel) (gu : OblId), gu ∉ G →
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) invN
        (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) -∗
      alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      layerLb γ.γc ℓ -∗ layerLb γ.γc ℓ₀ -∗ Wit.layer κ ℓ₀ -∗
      (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) -∗ Wit.layer gu ℓ -∗
      acqPost Φ i C G γ dq₁ dq₂ ℓ m R -∗ (γ ↪LOCK_AL{dq₁}) -∗ (γ ↪LOCK_CF{dq₂} ℓ) -∗
      embedFuels Nat.lt_wfRel.wf ν (embedMap G ℓ) -∗ Wit.fuels κ ℓ₀ α (witMap G ℓ) -∗
      Obl.assigned gu 1 -∗
      (γ.γt ↪◯MAP[my + 1]{.own (1 : Qp).half} (some (gu, ℓ, m) : TicketInfo)) -∗
      thKids i (G.insert gu) -∗ thCarriers i (G.insert gu) -∗ Obl.fuels (G.insert gu) 4 -∗
      threadExpr i C hl(v(&(loopV curr my)) #()) -∗
      lWP hl(v(&(loopV curr my)) #()) @ i; E {{ Φ }} := by
  intro α
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IHα =>
  intro gu hgu
  iintro #INV #ITK #CFl #CFl0 #Wl0 #GMEo0 #Wgu HΦ AL CF EFs WFs Agu GMEt0 HK HG HF HT
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  -- The atomic load, in the lock invariant: it observes the holder's unlock obligation.
  ihave Hacc := alwaysI_acc (E := E) (N := invN)
    (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) (invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockInv at H
  icases H with (Hdel | H)
  · iexfalso
    iapply ownAlive_full_false $$ AL Hdel
  iunfold lockInvAlive at H
  icases H with ⟨%n, %c, %tickets, %obls, Next, PtrCurr, GMAt, GMAo, %⟨Domt, Domo, hc0, hcn⟩,
    HMt, Hc⟩
  icases Obl.fuels_add 1 2 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G.insert gu) (R := {κ}) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_wit _ _ κ ℓ₀ $$ HG HF1 Wl0
  iintro ⟨HT, ⟨HG, HW⟩, PtrCurr⟩
  ihave Wc := Wit.creds_singleton κ $$ HW
  ihave %hlt := ghost_map_lookup $$ GMAt GMEt0
  have hmy := (Domt (my + 1)).mp (by simp [hlt])
  by_cases hc : c = my
  · -- My turn.
    obtain rfl : my = c := hc.symm
    iunfold holderSt at Hc
    icases Hc with (⟨%h, -⟩ | ⟨%hcn', %ℓ₁, %κu, #CFl1, #Wl1, #GMEo1, HE0, (Hn | #GMEt1)⟩)
    · iexfalso
      ipureintro
      omega
    · iunfold nextOwner at Hn
      icases Hn with ⟨%g, %μ, GMEt1, HE, Gg, Kk, Of, PtrCurr0, HR⟩
      icases ghost_map_elem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h⟩
      · iframe
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₁ ∧ m = μ := by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      imod ghost_map_update (none : TicketInfo) $$ GMAt GMEt with ⟨GMAt, GMEt⟩
      imod ghost_map_elem_persist $$ GMEt with #GMEt
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HE0] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n, my, insert tickets (my + 1) (none : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo
        isplitr
        · ipureintro
          exact ⟨dom_insert_same Domt hmy _, Domo, hc0, hcn⟩
        isplitl [HMt]
        · iapply tickets_update _ _ _ hlt _ $$ HMt
        · iunfold holderSt
          iright
          isplitr
          · ipureintro
            exact hcn'
          iexists ℓ, κu
          iframe CFl1 Wl1 GMEo1 HE0
          iright
          iexact GMEt
      imodintro
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_expr_simp
      iapply acquire_end i G γ dq₁ dq₂ ℓ m R E hE C Φ curr my gu κu hgu $$ ITK GMEt GMEo1 HΦ
        AL CF HK HG HF Gg Agu Kk Of PtrCurr0 HR HE HT
    · iexfalso
      ihave %h := ghost_map_elem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, m)) $$ [GMEt0]
      · iframe GMEt1 GMEt0
      simp at h
  · -- Not my turn: renew the container.
    icases (BigSepM.bigSepM_delete hlt).mp $$ HMt with ⟨Ht, HMt⟩
    iunfold ticketSt at Ht
    icases Ht with (⟨%κ', %h, #H1, -⟩ | %h | ⟨%g, %ℓ', %μ, %h, GMEt1, GMEo1, -, Kg, -⟩)
    · iexfalso
      ihave %h := ghost_map_elem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, m)) $$ [GMEt0]
      · iframe H1 GMEt0
      simp at h
    · iexfalso
      ipureintro
      omega
    icases ghost_map_elem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h'⟩
    · iframe
    obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ' ∧ m = μ := by
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      exact ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩
    imod Obl.discharge_leaf (E \ ↑invN) (.thread i) (G.insert gu) gu (by simp) $$ HK Kg Agu
      with ⟨HK, #Dgu⟩
    imod Th.carriers_erase_discharged (E \ ↑invN) i (G.insert gu) gu $$ HG Dgu with HG
    have hGgu : ∀ z, z ∈ (G.insert gu).erase gu ↔ z ∈ G := by
      intro z
      simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert]
      grind
    ihave HK := Par.kids_congr hGgu $$ HK
    ihave HG := Th.carriers_congr hGgu $$ HG
    ihave HF := Obl.fuels_erase gu _ _ $$ HF
    ihave HF := Obl.fuels_subset (B := G) _ (fun z hz => (hGgu z).mpr hz) $$ HF
    imod Obl.new (E \ ↑invN) (.thread i) G G ℓ (2 + 4) $$ [] HK HG with
      ⟨%gu', %hgu', HK, HG, Kgu', Agu', Fgu', #Wgu'⟩
    · iapply Par.le_thread
    icases (Obl.fuel_add gu' ℓ 2 4).mp $$ Fgu' with ⟨F2, F4⟩
    ihave HF := Obl.fuels_insert G gu' ℓ 2 $$ F2 HF
    imod ghost_map_update (some (gu', ℓ, m) : TicketInfo) $$ GMAt GMEt with ⟨GMAt, GMEt⟩
    icases ghost_map_elem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    have hDomt' := dom_insert_same Domt hmy (some (gu', ℓ, m) : TicketInfo)
    have hne : (vz c == vz my) = false := by simpa [vz] using hc
    icases Wc with (Wc | #Dκ)
    · -- A credit of `κ`: the next iteration, by witness induction.
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt Hc GMEt GMEo1 Kgu'] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, m) : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo Hc
        isplitr
        · ipureintro
          exact ⟨hDomt', Domo, hc0, hcn⟩
        iapply BigSepM.bigSepM_insert_delete.mpr
        iframe HMt
        iunfold ticketSt
        iright
        iright
        iexists gu', ℓ, m
        iframe GMEt GMEo1 CFl Kgu' Wgu'
        ipureintro
        omega
      imodintro
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_expr_simp
      lwp_step HT HG HF
      rw [hne]
      lwp_step HT HG HF
      lwp_expr_simp
      imod Wit.fuels_decr κ ℓ₀ α _ $$ WFs Wc with ⟨%α₀, %hα, WFs, Fs⟩
      ihave Fs := (bigSepM_witMap G ℓ).mp $$ Fs
      ihave Fs := Obl.fuels_init G 50 ℓ.succ $$ Fs
      icases Obl.fuels_add_nat 4 46 50 G rfl $$ Fs with ⟨Fs, -⟩
      ihave HF4 := Obl.fuels_insert G gu' ℓ 4 $$ F4 Fs
      iapply IHα α₀ hα gu' hgu' $$ INV ITK CFl CFl0 Wl0 GMEo0 Wgu' HΦ AL CF EFs WFs Agu' GMEt0 HK
        HG HF4 HT
    · -- `κ` is discharged: the holder has changed, by the outer induction.
      iunfold holderSt at Hc
      icases Hc with (⟨%h2, -⟩ | ⟨%hcn', %ℓ₁, %κ₁, #CFl1, #Wl1, #GMEo1', HE1, Hn1⟩)
      · iexfalso
        ipureintro
        omega
      by_cases hpc' : prev = c
      · -- The same holder: its `finallyI` on `κ` is still in the invariant.
        iexfalso
        subst hpc'
        ihave %h := ghost_map_elem_agree _ _ _ _ (some κ₁) (some κ) $$ [GMEo1']
        · iframe GMEo1' GMEo0
        cases h
        iunfold finallyI at HE1
        iapply untilI_discharged_false $$ HE1 Dκ
      ihave %hlo := ghost_map_lookup $$ GMAo GMEo0
      have hp := (Domo (prev + 1)).mp (by simp [hlo])
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((Domt (prev + 1)).mpr hp)
      have hv'' : get? (PartialMap.delete tickets (my + 1)) (prev + 1) = some v' := by
        rw [LawfulPartialMap.get?_delete]
        split
        next h => exact absurd h (by omega)
        next => exact hv'
      icases (BigSepM.bigSepM_lookup_acc hv'').mp $$ HMt with ⟨Ht, HMt⟩
      icases ticketSt_obl _ _ _ c n (prev + 1) κ $$ Ht GMEo0 with ⟨%hle, Ht⟩
      ihave HMt := HMt $$ Ht
      have hpc : prev < c := by omega
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HE1 Hn1 GMEt GMEo1 Kgu'] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, m) : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo
        isplitr
        · ipureintro
          exact ⟨hDomt', Domo, hc0, hcn⟩
        isplitl [HMt GMEt GMEo1 Kgu']
        · iapply BigSepM.bigSepM_insert_delete.mpr
          iframe HMt
          iunfold ticketSt
          iright
          iright
          iexists gu', ℓ, m
          iframe GMEt GMEo1 CFl Kgu' Wgu'
          ipureintro
          omega
        · iunfold holderSt
          iright
          isplitr
          · ipureintro
            exact hcn'
          iexists ℓ₁, κ₁
          iframe CFl1 Wl1 GMEo1' HE1 Hn1
      imodintro
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_expr_simp
      lwp_step HT HG HF
      rw [hne]
      lwp_step HT HG HF
      lwp_expr_simp
      have hν' : (my - c).toNat < ν := by omega
      imod embedFuels_decr Nat.lt_wfRel.wf _ hν' $$ EFs with ⟨EFs, Fs⟩
      ihave Fs := (bigSepM_embedMap G ℓ).mp $$ Fs
      icases (Obl.fuel_add_set G ℓ.succ 50 (50 * ▽)).mp $$ Fs with ⟨Fs, Fsloop⟩
      ihave Fs := Obl.fuels_init G 50 ℓ.succ $$ Fs
      icases Obl.fuels_add_nat 4 46 50 G rfl $$ Fs with ⟨Fs, -⟩
      ihave HF4 := Obl.fuels_insert G gu' ℓ 4 $$ F4 Fs
      icases ownLayer_lb_le γ dq₂ ℓ ℓ₁ $$ CF CFl1 with ⟨%hℓ₁, CF⟩
      iapply IH _ hν' c κ₁ ℓ₁ gu' rfl (by omega) hℓ₁ hgu' $$ INV ITK CFl CFl1 Wl1 GMEo1' Wgu'
        HΦ AL CF EFs Fsloop Agu' GMEt0 HK HG HF4 HT

/-- The loop of `acquire`, by embedded well-founded induction on the number of tickets ahead. -/
theorem acquire_loop (X : NextCell GF) (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (m : Measure) (R : IProp GF) {r : GF.I} [HasRank R r]
    (E : CoPset) (hE : ↑ticketLockN ⊆ E)
    (C : List ECtxItem) (Φ : Val → IProp GF) (next curr : Loc) (my : Int) (ν : Nat) :
    AcqLoopSpec X i G γ dq₁ dq₂ ℓ m R E C Φ next curr my ν := by
  induction ν using Nat.strongRecOn with
  | _ ν IH =>
    intro prev κ ℓ₀ gu hν hprev hℓ₀ hgu
    iintro #INV #ITK #CFl #CFl0 #Wl0 #GMEo0 #Wgu HΦ AL CF EFs Fsloop Agu GMEt0 HK HG HF HT
    icases Wit.fuels_init κ ℓ₀ $$ Wl0 with ⟨%α, WFs⟩
    imod Wit.fuels_add_map κ ℓ₀ α ∅ G ℓ.succ 50 (Ordinals.Ordinal.lt_succ_iff.mpr hℓ₀) $$
      WFs Fsloop with WFs
    iapply acquire_loop_inner X i G γ dq₁ dq₂ ℓ m R E hE C Φ next curr my ν prev κ ℓ₀ hν hprev
      IH α gu hgu $$ INV ITK CFl CFl0 Wl0 GMEo0 Wgu HΦ AL CF EFs WFs Agu GMEt0 HK HG HF HT

theorem acquire_spec_with : ∃ μ : Measure, ∀ (X : NextCell GF) (m : Measure) (i : ThreadId)
    (G : OblIds) (tl : Val) (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF)
    {r : GF.I} [HasRank R r] (E : CoPset) (_ : ↑ticketLockN ⊆ E) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓ.succ μ) ∗ (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗
          isFairLockWith X tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i; E
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗
        (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R }}} := by
  refine ⟨20 + ((50 + 50 * ▽) * ℵ + 50 * ▽), ?_⟩
  intro X m i G tl γ dq₁ dq₂ ℓ R r _ E hE C
  iintro %Φ !> ⟨HT, HK, HG, Fs, AL, CF, #IFL⟩ HΦ
  icases (Obl.fuel_add_set G ℓ.succ 20 _).mp $$ Fs with ⟨HF, Fsloop⟩
  ihave HF := Obl.fuels_init G 20 ℓ.succ $$ HF
  unfold isFairLockWith
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold acquire
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(faa(#next, #1)) HT
  -- The atomic FAA, in the lock invariant.
  ihave Hacc := alwaysI_acc (E := E) (N := invN)
    (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) (invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockInv at H
  icases H with (Hdel | H)
  · iexfalso
    iapply ownAlive_full_false $$ AL Hdel
  iunfold lockInvAlive at H
  icases H with ⟨%n, %c, %tickets, %obls, Next, PtrCurr, GMAt, GMAo, %⟨Domt, Domo, hc0, hcn⟩,
    HMt, Hc⟩
  icases Obl.fuels_add 1 12 G $$ HF with ⟨HF1, HF⟩
  imod X.faa E next n hE $$ Next with ⟨PtrNext, CloseNext⟩
  iapply lwp_faa (G := G) (R := ∅) $$ [HT HG HF1 PtrNext]
  · iframe HT PtrNext
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrNext⟩
  imod CloseNext $$ PtrNext with Next
  imodintro
  -- A new container, at the lock's layer, to receive the unlock obligation.
  imod Obl.new (E \ ↑invN) (.thread i) G G ℓ 12 $$ [] HK HG with
    ⟨%gu, %hgu, HK, HG, Kgu, Agu, Fgu, #Wgu⟩
  · iapply Par.le_thread
  ihave HF := Obl.fuels_insert G gu ℓ 12 $$ Fgu HF
  icases ownLayer_lb γ dq₂ ℓ $$ CF with ⟨CF, #CFl⟩
  iunfold holderSt at Hc
  icases Hc with (⟨%hcn', PtrCurr0, HR⟩ | ⟨%hcn', Hc⟩)
  · -- The lock is free: the unlock obligation, in the container, and the token.
    subst hcn'
    imod untilI_alloc (E := E \ ↑invN) (.obl gu) ∅ ∅ ℓ m $$ [] Kgu [] with
      ⟨%κu, -, Kgu, -, Kk, Of, #Wlku, ALLOC⟩
    · iapply Par.le_obl gu Ordinals.Ordinal.le_rfl $$ Wgu
    · iempintro
    imod ALLOC $$ %(E \ ↑invN) %eventuallyN %iprop(True) %(released curr c R) %_ %_ %_
      %inferInstance %inferInstance %inferInstance [] with HU
    · ipureintro
      trivial
    icases untilI_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
      (Qp.half_add_half 1).symm $$ HU with ⟨HU1, HU2⟩
    obtain ⟨hft, Domt'⟩ := dom_insert_succ Domt hc0 (none : TicketInfo)
    obtain ⟨hfo, Domo'⟩ := dom_insert_succ Domo hc0 (some κu : Option OblId)
    imod ghost_map_insert (c + 1) (none : TicketInfo) hft $$ GMAt with ⟨GMAt, GMEt⟩
    imod ghost_map_elem_persist $$ GMEt with #GMEt
    imod ghost_map_insert (c + 1) (some κu) hfo $$ GMAo with ⟨GMAo, GMEo⟩
    imod ghost_map_elem_persist $$ GMEo with #GMEo
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HU1] with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists c + 1, c, insert tickets (c + 1) (none : TicketInfo),
        insert obls (c + 1) (some κu : Option OblId)
      iframe Next PtrCurr GMAt GMAo
      isplitr
      · ipureintro
        exact ⟨Domt', Domo', hc0, by omega⟩
      isplitl [HMt]
      · iapply tickets_insert γ.γt γ.γo γ.γc tickets _ hft $$ HMt
        iunfold ticketSt
        iright
        ileft
        ipureintro
        rfl
      · iunfold holderSt
        iright
        isplitr
        · ipureintro
          omega
        iexists ℓ, κu
        iunfold finallyI
        iframe CFl Wlku GMEo HU1
        iright
        iexact GMEt
    imodintro
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    icases Obl.fuels_add 4 5 _ $$ HF with ⟨HF, -⟩
    iapply acquire_mine i G γ dq₁ dq₂ ℓ m R E hE C Φ curr c gu κu hgu $$ ITK GMEt GMEo HΦ
      AL CF HK HG HF [Kgu] Agu Kk Of PtrCurr0 HR [HU2] HT
    · iapply Par.kids_congr _ $$ Kgu
      intro z
      simp
    · iunfold finallyI
      iexact HU2
  · -- The lock is taken: wait in the container.
    obtain ⟨hft, Domt'⟩ := dom_insert_succ Domt (by omega) (some (gu, ℓ, m) : TicketInfo)
    obtain ⟨hfo, Domo'⟩ := dom_insert_succ Domo (by omega) (none : Option OblId)
    imod ghost_map_insert (n + 1) (some (gu, ℓ, m) : TicketInfo) hft $$ GMAt with ⟨GMAt, GMEt⟩
    icases ghost_map_elem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    imod ghost_map_insert (n + 1) (none : Option OblId) hfo $$ GMAo with ⟨GMAo, GMEo⟩
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt Hc GMEt GMEo Kgu] with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists n + 1, c, insert tickets (n + 1) (some (gu, ℓ, m) : TicketInfo),
        insert obls (n + 1) (none : Option OblId)
      iframe Next PtrCurr GMAt GMAo
      isplitr
      · ipureintro
        exact ⟨Domt', Domo', hc0, by omega⟩
      isplitl [HMt GMEt GMEo Kgu]
      · iapply tickets_insert γ.γt γ.γo γ.γc tickets _ hft $$ HMt
        iunfold ticketSt
        iright
        iright
        iexists gu, ℓ, m
        iframe GMEt GMEo CFl Kgu Wgu
        ipureintro
        omega
      · iapply holderSt_mono_n γ.γt γ.γo γ.γc curr R hcn'
        iunfold holderSt
        iright
        isplitr
        · ipureintro
          exact hcn'
        iexact Hc
    imodintro
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    lwp_step HT HG HF
    lwp_expr_simp
    icases Obl.fuels_add 4 5 _ $$ HF with ⟨HF, -⟩
    -- My turn, or wait: the first check, in the lock invariant.
    iapply fupd_lwp
    ihave Hacc := alwaysI_acc (E := E) (N := invN)
      (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) (invN_subset hE) $$ INV
    imod Hacc with ⟨H, Hclose⟩
    iunfold lockInv at H
    icases H with (Hdel | H)
    · iexfalso
      iapply ownAlive_full_false $$ AL Hdel
    iunfold lockInvAlive at H
    icases H with ⟨%n', %c', %tickets', %obls', Next, PtrCurr, GMAt, GMAo,
      %⟨Domt₁, Domo₁, hc0', hcn''⟩, HMt, Hc⟩
    ihave %hlt := ghost_map_lookup $$ GMAt GMEt0
    have hmy := (Domt₁ (n + 1)).mp (by simp [hlt])
    icases (BigSepM.bigSepM_lookup_acc hlt).mp $$ HMt with ⟨Ht, HMt⟩
    icases ticketSt_waiting _ _ _ c' n' (n + 1) _ $$ Ht GMEt0 with ⟨%hle, Ht, GMEt0⟩
    ihave HMt := HMt $$ Ht
    iunfold holderSt at Hc
    icases Hc with (⟨%h, -⟩ | ⟨%hcn2, %ℓ₀, %κ, #CFl0, #Wl0, #GMEo0, HE0, Hn⟩)
    · iexfalso
      ipureintro
      omega
    by_cases hmine : n = c'
    · -- My turn.
      obtain rfl := hmine
      icases Hn with (Hn | #GMEt1)
      rotate_left
      · iexfalso
        ihave %h := ghost_map_elem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, m)) $$
          [GMEt0]
        · iframe GMEt1 GMEt0
        simp at h
      iunfold nextOwner at Hn
      icases Hn with ⟨%g, %μ, GMEt1, HE, Gg, Kk, Of, PtrCurr0, HR⟩
      icases ghost_map_elem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h⟩
      · iframe
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₀ ∧ m = μ := by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      imod ghost_map_update (none : TicketInfo) $$ GMAt GMEt with ⟨GMAt, GMEt⟩
      imod ghost_map_elem_persist $$ GMEt with #GMEt
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HE0] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n', n, insert tickets' (n + 1) (none : TicketInfo), obls'
        iframe Next PtrCurr GMAt GMAo
        isplitr
        · ipureintro
          exact ⟨dom_insert_same Domt₁ ⟨by omega, hmy.2⟩ _, Domo₁, hc0', hcn''⟩
        isplitl [HMt]
        · iapply tickets_update _ _ _ hlt _ $$ HMt
        · iunfold holderSt
          iright
          isplitr
          · ipureintro
            exact hcn2
          iexists ℓ, κ
          iframe CFl0 Wl0 GMEo0 HE0
          iright
          iexact GMEt
      imodintro
      iapply acquire_mine i G γ dq₁ dq₂ ℓ m R E hE C Φ curr n gu κ hgu $$ ITK GMEt GMEo0 HΦ
        AL CF HK HG HF Gg Agu Kk Of PtrCurr0 HR HE HT
    · -- Not my turn: the loop.
      have hlt' : c' < n := by omega
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HE0 Hn] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n', c', tickets', obls'
        iframe Next PtrCurr GMAt GMAo HMt
        isplitr
        · ipureintro
          exact ⟨Domt₁, Domo₁, hc0', hcn''⟩
        iunfold holderSt
        iright
        isplitr
        · ipureintro
          exact hcn2
        iexists ℓ₀, κ
        iframe CFl0 Wl0 GMEo0 HE0 Hn
      imodintro
      icases ownLayer_lb_le γ dq₂ ℓ ℓ₀ $$ CF CFl0 with ⟨%hℓ₀, CF⟩
      icases (Obl.fuel_add_set G ℓ.succ _ _).mp $$ Fsloop with ⟨Fs1, Fs2⟩
      imod embedFuels_add_map Nat.lt_wfRel.wf (n - c').toNat ∅ G ℓ.succ (50 + 50 * ▽) $$
        [] Fs1 with EFs
      · iapply embedFuels_init
      iapply acquire_loop X i G γ dq₁ dq₂ ℓ m R E hE C Φ next curr n ((n - c').toNat) c' κ ℓ₀
        gu rfl hlt' hℓ₀ hgu $$ INV ITK CFl CFl0 Wl0 GMEo0 Wgu HΦ AL CF EFs Fs2 Agu GMEt0 HK HG HF
        HT

theorem acquire_spec : ∃ μ : Measure, ∀ (m : Measure) (i : ThreadId) (G : OblIds)
    (tl : Val) (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I}
    [HasRank R r] (E : CoPset) (_ : ↑ticketLockN ⊆ E) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓ.succ μ) ∗ (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗
          isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i; E
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗
        (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R }}} :=
  acquire_spec_with.imp fun _ h => h .pointsTo

end Acquire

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
    ⊢@{IProp GF} finallyI eventuallyN κ q (released curr c R) ⊨ₜ releasedTrSpec curr c := by
  unfold finallyI
  exact guarAt_untilI_valid (by rw [Rank.max_zero_left]; exact Rank.lt_succ r)
    (guarAt_true (P := iprop(True))) (guar_released curr c R)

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
    IntoGuarAt (Expr := Exp) (State := State) s (isFairLock tl γ R) (fairLockTrSpec tl) :=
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
    IntoGuarAt (Expr := Exp) (State := State) s (isFairLockAlive tl γ R)
      (aliveFairLockTrSpec tl) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isFairLockAlive tl γ R⟩

/-- A persistent alive token (as the queue keeps) rules out deletion, hence the left disjunct
of `lockInv`: the lock invariant is registered under its alive branch. -/
theorem isFairLockWith_register_alive (X : NextCell GF) (E : CoPset) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (hE : ↑invN ⊆ E) :
    isFairLockWith X tl γ R ⊢ (γ ↪LOCK_AL{.discard}) -∗ |={E}=>m isFairLockAliveWith X tl γ R := by
  iintro #H #AL
  unfold isFairLockWith
  icases H with ⟨%next, %curr, %htl, #I, #K⟩
  imod alwaysI_register (Expr := Exp) (State := State) (E := E) (N := invN)
    (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R)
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
