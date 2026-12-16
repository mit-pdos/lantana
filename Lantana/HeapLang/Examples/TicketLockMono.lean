/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Lib.MonoZ
public import Lantana.BaseLogic.Ranks
public import Lantana.HeapLang.Examples.TicketLock

/-! # The ticket lock whose guarantee records that `next` never decreases

The program and the specifications of `TicketLock`, for a lock invariant that keeps `next` by
`monoCell`: half of `next`'s points-to beside `nextGe γm next n`, a registration of the mono cell
`monoInv γm next`, which holds the other half and the authority over the lower bounds of `next`.
The registration reads on traces as `nextGeTrSpec next n` (`next ≥ n`, or `next` freed); it is
the only guarantee of the examples proved by hand (`guar_monoInv`). `faa` raises the authority and
registers the cell again; `free` leaves half of the freed points-to in it. The guarantees keep the
registration, so a lock that cannot be deleted is starvation free with no hypothesis about `next`
(`aliveFairLock_starvationFree`).

See `TicketLock.NextCell` for what the lock invariant asks of its part of `next`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLockMono

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (vz vLock ticketLockN invN eventuallyN tokenN TicketInfo
  TMap q14 ptsSpec)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

/-! ## Namespaces -/

/-- The namespace of the mono cell. -/
def monoN : Namespace := ticketLockN.@"mono"

/-- The mono cell's namespace is outside the invariant's. -/
theorem monoN_subset {E : CoPset} (h : ↑ticketLockN ⊆ E) : (↑monoN : CoPset) ⊆ E \ ↑invN := by
  intro p hp
  refine Iris.Std.LawfulSet.mem_diff.mpr ⟨nclose_subseteq' _ h p hp, fun h' => ?_⟩
  exact ndot_ne_disjoint ticketLockN (by decide : "mono" ≠ "inv") p ⟨hp, h'⟩

/-! ## Ghost state -/

/-- The cameras of the ticket lock with a monotone `next`: those of `TicketLock` and the monotone
integers. -/
class TicketLockMonoG (GF : WorldSig) extends TicketLock.TicketLockG GF where
  [monoG : MonoZG GF]

attribute [reducible, instance] TicketLockMonoG.monoG

/-- The ghost names of a ticket lock with a monotone `next`: those of `TicketLock` and the lower
bounds `γm` of `next`. -/
structure TicketLockName extends TicketLock.TicketLockName where
  /-- The lower bounds of `next`. -/
  γm : GName

/-- The ghost state of `TicketLock` is reused through this coercion. -/
instance : Coe TicketLockName TicketLock.TicketLockName := ⟨TicketLockName.toTicketLockName⟩

/-! ## The mono cell -/

section MonoCell
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF] [FairChoices Idx]

/-- The mono cell: the authority over the lower bounds of `next`, with half of `next`'s
points-to (`delete` leaves half of its freed points-to). -/
def monoInv (γm : GName) (next : Loc) : IProp GF :=
  iprop(∃ w : Int, (γm ↪●MZ w) ∗
    (next ↦{.own (1 : Qp).half} some (vz w) ∨ next ↦{.own (1 : Qp).half} (none : Option Val)))

instance monoInv_hasRank (γm : GName) (next : Loc) :
    HasRank (monoInv (GF := GF) γm next) Rank.zero := by
  unfold monoInv; infer_instance

/-- `next ≥ v`, or `next` has been freed. -/
def nextGeTrSpec (next : Loc) (v : Int) : TrProp (EventCfg Exp State Empty) :=
  (∃ₜ w : Int, ⌜v ≤ w⌝ₜ ∧ₜ ptsSpec next 1 (vz w)) ∨ₜ freedTrSpec next

/-- The registration of the mono cell for the value `v`. -/
def nextGe (γm : GName) (next : Loc) (v : Int) : IProp GF :=
  alwaysIGuar monoN (monoInv γm next) (nextGeTrSpec next v)

instance nextGe_persistent (γm : GName) (next : Loc) (v : Int) :
    Persistent (nextGe (GF := GF) γm next v) := by
  unfold nextGe; infer_instance

instance nextGe_hasRank (γm : GName) (next : Loc) (v : Int) :
    HasRank (nextGe (GF := GF) γm next v) (Rank.succ Rank.zero) := by
  unfold nextGe; infer_instance

/-- The cell guarantees `next ≥ v` (or `next` freed) once `v` is a lower bound. -/
theorem guar_monoInv (γm : GName) (next : Loc) (v : Int) :
    (γm ↪◯MZ v) ⊢@{IProp GF} monoInv γm next ⊨ₜ nextGeTrSpec next v := by
  iintro #Lb
  iapply guar_mono (P := iprop((∃ w : Int, ⌜v ≤ w⌝ ∗
      next ↦{.own (1 : Qp).half} some (vz w)) ∨ next ↦{.own (1 : Qp).half} (none : Option Val)))
    Rank.le_rfl $$ []
  · imodintro
    iintro H
    iunfold monoInv at H
    icases H with ⟨%w, A, (P | F)⟩
    · ihave %⟨-, h⟩ := MonoZ.auth_lb_own_valid γm _ w v $$ A Lb
      ileft
      iexists w
      iframe P
      ipureintro
      exact h
    · iright
      iexact F
  unfold nextGeTrSpec
  iapply guar_or Rank.le_rfl Rank.le_rfl
  · iapply guarAt_exists
    iintro %w
    iapply guar_sep Rank.le_rfl Rank.le_rfl
    · iapply guarAt_pure
    · iapply guarAt_stateFact (next ↦{.own (1 : Qp).half} some (vz w))
  · iapply guarAt_stateFact (next ↦{.own (1 : Qp).half} (none : Option Val))

/-- The allocation of the cell, with its first registration. -/
theorem nextGe_alloc (E : CoPset) (γm : GName) (next : Loc) (v : Int) :
    (γm ↪◯MZ v) ⊢@{IProp GF} monoInv γm next -∗ |={E}=>m nextGe γm next v := by
  iintro #Lb HI
  unfold nextGe
  iapply alwaysIGuar_alloc $$ [] HI
  iapply guar_monoInv $$ Lb

/-- A new registration, with a new lower bound (the invariant is that of an earlier one). -/
theorem nextGe_register (E : CoPset) (γm : GName) (next : Loc) (v v' : Int)
    (hN : ↑monoN ⊆ E) :
    nextGe γm next v' ⊢@{IProp GF} (γm ↪◯MZ v) -∗ |={E}=>m nextGe γm next v := by
  iintro #NG #Lb
  unfold nextGe
  iapply alwaysIGuar_register hN $$ [] []
  · iapply alwaysIGuar_inv $$ NG
  · iapply guar_monoInv $$ Lb

/-- Opening the mono cell beside the lock invariant's half of `next`: the whole points-to and the
authority, which the cell takes back. -/
theorem nextGe_acc_half {E : CoPset} (γm : GName) (next : Loc) (n : Int) (hN : ↑monoN ⊆ E) :
    next ↦{.own (1 : Qp).half} some (vz n) ∗ nextGe γm next n ⊢@{IProp GF}
      |={E, E \ ↑monoN}=> next ↦ some (vz n) ∗ (γm ↪●MZ n) ∗
        (monoInv γm next ={E \ ↑monoN, E}=∗ True) := by
  iintro ⟨Half, #NG⟩
  unfold nextGe
  imod alwaysIGuar_acc hN $$ NG with ⟨HJ, CloseJ⟩
  iunfold monoInv at HJ
  icases HJ with ⟨%w, Auth, (Half0 | Fr)⟩
  rotate_left
  · iexfalso
    ihave %h := pointsTo_agree (l := next) $$ [Half Fr]
    · iframe
    simp at h
  ihave %h := pointsTo_agree (l := next) $$ [Half Half0]
  · iframe
  obtain rfl : w = n := by simpa [vz] using h
  imodintro
  iframe Auth CloseJ
  iapply (pointsTo_halves next _).mpr
  iframe

/-! ## The lock invariant's part of `next` -/

/-- The lock invariant keeps half of `next ↦ n` and the registration of the mono cell for `n`;
`faa` increments the authority with `next` and registers the cell for `n + 1`, `free` leaves half
of the freed points-to in the cell. -/
abbrev monoCell (γm : GName) : TicketLock.NextCell GF where
  own next n := iprop(next ↦{.own (1 : Qp).half} some (vz n) ∗ nextGe γm next n)
  own_hasRank _ _ := inferInstance
  faa E next n hE := by
    iintro ⟨Half, #NG⟩
    imod nextGe_acc_half γm next n (monoN_subset hE) $$ [Half] with ⟨PtrNext, Auth, CloseJ⟩
    · iframe Half NG
    imod fupd_mask_subseteq (E₁ := (E \ ↑invN) \ ↑monoN) Std.LawfulSet.empty_subset with Hclose
    imodintro
    iframe PtrNext
    iintro PtrNext
    imod Hclose
    icases (pointsTo_halves next _).mp $$ PtrNext with ⟨Half, Half0⟩
    imod MonoZ.own_update γm n (n + 1) (by omega) $$ Auth with ⟨Auth, #Lb⟩
    imod CloseJ $$ [Auth Half0] with -
    · iunfold monoInv
      iexists n + 1
      iframe Auth
      ileft
      iexact Half0
    imod nextGe_register (E \ ↑invN) γm next (n + 1) n (monoN_subset hE) $$ NG Lb with #NG1
    imodintro
    iframe Half NG1
  free E next n hE := by
    iintro ⟨Half, #NG⟩
    imod nextGe_acc_half γm next n (nclose_subseteq' _ hE) $$ [Half] with ⟨PtrNext, Auth, CloseJ⟩
    · iframe Half NG
    imod fupd_mask_subseteq (E₁ := E \ ↑monoN) Std.LawfulSet.empty_subset with Hclose
    imodintro
    iframe PtrNext
    iintro Fr
    imod Hclose
    icases (pointsTo_halves next _).mp $$ Fr with ⟨Fr, -⟩
    imod CloseJ $$ [Auth Fr] with -
    · iunfold monoInv
      iexists n
      iframe Auth
      iright
      iexact Fr
    imodintro
    ipureintro
    trivial

end MonoCell

/-! ## The invariants

Those of `TicketLock`, whose invariant keeps `next` by `monoCell`. -/

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF] [FairChoices Idx]

/-- The ticket lock `tl` with ghost names `γ`, protecting `R`. -/
def isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  TicketLock.isFairLockWith (monoCell γ.γm) tl γ.toTicketLockName R

instance isFairLock_hasRank (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (isFairLock tl γ R) (Rank.succ (Rank.succ r)) := by
  unfold isFairLock; infer_instance

/-- A lock that cannot be deleted (its holder keeps `γ ↪LOCK_AL{.discard}`). -/
def isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  TicketLock.isFairLockAliveWith (monoCell γ.γm) tl γ.toTicketLockName R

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
  TicketLock.isFairLockAliveWith_isFairLockWith _ tl γ.toTicketLockName R

end Invariant

/-! ## Specifications

The specifications of `TicketLock`, for this lock: those of `TicketLock` over `monoCell`. -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF] [FairChoices Idx]
open Lantana.HeapLang.Examples.TicketLock (lockToken)

theorem init_spec : ∃ μ : Measure, ∀ (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (E : CoPset) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.init) #()) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) }}}
        hl(v(&TicketLock.init) #()) @ i; E
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(&tl) ∗
        thCarriers i G ∗ (γ ↪LOCK_AL) ∗ (γ ↪LOCK_CF ℓ) ∗
        (∀ (E₁ : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E₁}=>m isFairLock tl γ R) }}} := by
  obtain ⟨μ, h⟩ := TicketLock.init_spec_with (GF := GF)
  refine ⟨μ, fun ℓ i G E C => ?_⟩
  iintro %Φ !> Hpre HΦ
  imod MonoZ.own_alloc 0 (by omega) with ⟨%γm, Auth, #Lb⟩
  iapply h ℓ i G E C $$ Hpre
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

theorem release_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (R : IProp GF) {r : GF.I} [HasRank R r]
    (κu : OblId) (E : CoPset)
    (_ : ↑ticketLockN ⊆ E) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.release) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          TicketLock.lockToken γ κu ∗ R ∗ (γ ↪LOCK_AL{dq}) ∗ isFairLock tl γ R }}}
        hl(v(&TicketLock.release) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ (γ ↪LOCK_AL{dq}) }}} :=
  TicketLock.release_spec_with.imp fun _ h i G tl γ => h (monoCell γ.γm) i G tl γ

theorem delete_spec : ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r]
    (κu : OblId) (E : CoPset) (_ : ↑ticketLockN ⊆ E)
    (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.delete) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          TicketLock.lockToken γ κu ∗ R ∗ (γ ↪LOCK_AL) ∗ isFairLock tl γ R }}}
        hl(v(&TicketLock.delete) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ R }}} :=
  TicketLock.delete_spec_with.imp fun _ h i G tl γ => h (monoCell γ.γm) i G tl γ

theorem acquire_spec : ∃ μ : Measure, ∀ (m : Measure) (i : ThreadId) (G : OblIds)
    (tl : Val) (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I}
    [HasRank R r] (E : CoPset) (_ : ↑ticketLockN ⊆ E) (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.acquire) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g ℓ.succ μ) ∗ (γ ↪LOCK_AL{dq₁}) ∗
          (γ ↪LOCK_CF{dq₂} ℓ) ∗ isFairLock tl γ R }}}
        hl(v(&TicketLock.acquire) v(&tl)) @ i; E
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗
        (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R }}} :=
  TicketLock.acquire_spec_with.imp fun _ h m i G tl γ => h (monoCell γ.γm) m i G tl γ

end Specs

/-! ## Temporal guarantees

As in `TicketLock`: the guarantees keep the trace content of the invariants (the values of
`next` and `curr`, the `finallyI` of the unlock obligation of ticket `c + 1`) and, here, the
mono cell's registration for the current `n`, `□ₜ nextGeTrSpec next n`; the ghost conjuncts are
dropped. The token's invariant and its guarantee are those of `TicketLock`. -/

section Guarantee

/-- The guarantee of the alive branch of the lock invariant: that of `TicketLock`, with the mono
cell's registration for `n`. -/
def lockInvAliveTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (n : Int) (c : Int), (ptsSpec next (1 : Qp).half (vz n) ∧ₜ □ₜ nextGeTrSpec next n) ∧ₜ
    ptsSpec curr q14 (vz c) ∧ₜ ⌜0 ≤ c ∧ c ≤ n⌝ₜ ∧ₜ TicketLock.holderTrSpec curr c n

/-- The guarantee of the lock invariant: its left disjunct (a deleted lock) is ghost state. -/
def lockInvTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∨ₜ lockInvAliveTrSpec next curr

/-- The guarantee of `isFairLock`, vacuous on traces since the lock can be deleted; see
`guar_isFairLockAlive`. -/
def fairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvTrSpec next curr ∧ₜ
    □ₜ TicketLock.lockTokenInvTrSpec curr

/-- The guarantee of a lock that cannot be deleted. -/
def aliveFairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  fairLockTrSpec tl ∧ₜ
    ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvAliveTrSpec next curr

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockMonoG GF] [FairChoices Idx]

/-- A registration of the mono cell guarantees its reading from then on. -/
theorem guar_nextGe (γm : GName) (next : Loc) (v : Int) :
    ⊢@{IProp GF} nextGe γm next v ⊨ₜ □ₜ nextGeTrSpec next v := by
  unfold nextGe
  exact guarAt_alwaysIGuarAt (Rank.lt_succ _)

theorem guar_lockInvAlive (γt γo γc γm : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] :
    ⊢@{IProp GF} TicketLock.lockInvAlive (monoCell γm) γt γo γc next curr R ⊨ₜ
      lockInvAliveTrSpec next curr := by
  unfold TicketLock.lockInvAlive lockInvAliveTrSpec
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
  iapply TicketLock.guar_holderSt

theorem guar_lockInv (γt γo γc γa γm : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] :
    ⊢@{IProp GF} TicketLock.lockInv (monoCell γm) γt γo γc γa next curr R ⊨ₜ
      lockInvTrSpec next curr := by
  unfold TicketLock.lockInv lockInvTrSpec
  iapply (guar_or (Rank.zero_le _) Rank.le_rfl :
    _ ⊢ _ -∗ TicketLock.lockInv (monoCell γm) γt γo γc γa next curr R ⊨ₜ _)
  · iapply guarAt_true
  · iapply guar_lockInvAlive

theorem guar_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    ⊢@{IProp GF} isFairLock tl γ R ⊨ₜ fairLockTrSpec tl := by
  unfold isFairLock TicketLock.isFairLockWith fairLockTrSpec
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
  unfold isFairLockAlive TicketLock.isFairLockAliveWith aliveFairLockTrSpec
  iapply (guar_sep Rank.le_rfl Rank.le_rfl : _ ⊢ _ -∗ isFairLockAlive tl γ R ⊨ₜ _)
  · iapply (show ⊢@{IProp GF} TicketLock.isFairLockWith (monoCell γ.γm) tl γ.toTicketLockName R
      ⊨ₜ _ from guar_isFairLock tl γ R)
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
  TicketLock.isFairLockWith_register_alive _ E tl γ.toTicketLockName R hE

end Guarantee

/-! ## Progress of the lock, at the level of traces

The notions of `TicketLock` (`TicketLock.releaseProgress`, `TicketLock.nextMonotone`,
`TicketLock.starvationFree`): a lock that cannot be deleted makes release progress, and here its
`next` never decreases, hence it is starvation free. -/

section Trace

theorem lockInvAliveTrSpec_releaseProgress (next curr : Loc) :
    (□ₜ lockInvAliveTrSpec next curr) ⊆
      TicketLock.releaseProgress next curr := by
  intro τ h m hm n c hn hc hlt
  obtain ⟨n', c', ⟨hn', -⟩, hc', -, hcase⟩ := h m hm
  obtain rfl : n = n' := by
    simpa [vz] using TicketLock.state_pointsToSat_agree (dq₁ := .own 1)
      (dq₂ := .own (1 : Qp).half) hn hn'
  obtain rfl : c = c' := by
    simpa [vz] using TicketLock.state_pointsToSat_agree (dq₁ := .own 1) (dq₂ := .own q14) hc hc'
  rcases hcase with ⟨h, -⟩ | ⟨-, m', hm', ⟨hpts, -⟩, -⟩
  · exact absurd (show c = n from h) (by have : c < n := hlt; omega)
  · exact ⟨m', hm', hpts, fun _ _ _ => trivial⟩

/-- `next` never decreases: at each position, the mono cell's registration for the current `n`
gives `next ≥ n` or `next` freed from then on, and the alive branch keeps `next` allocated. -/
theorem lockInvAliveTrSpec_nextMonotone (next curr : Loc) :
    (□ₜ lockInvAliveTrSpec next curr) ⊆ TicketLock.nextMonotone next := by
  rintro ⟨k, τf⟩ hal m hm n hn m' hm'
  dsimp only at hm hm'
  obtain ⟨n₀, c₀, ⟨hn₀, hge⟩, -⟩ := hal m hm
  obtain ⟨n₁, c₁, ⟨hn₁, -⟩, -⟩ := hal m' (by dsimp only; omega)
  obtain rfl : n = n₀ := by
    simpa [vz] using TicketLock.state_pointsToSat_agree (dq₁ := .own 1)
      (dq₂ := .own (1 : Qp).half) hn hn₀
  rcases hge m' hm' with ⟨w, hw, hnw⟩ | hfr
  · exact ⟨w, hnw, hw⟩
  · exact (state_pointsToSat_freedSat (dq := .own (1 : Qp).half) hn₁ hfr).elim

theorem aliveFairLock_releaseProgress (tl : Val)
    (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ TicketLock.releaseProgress next curr τ := by
  obtain ⟨-, next, curr, htl, hal⟩ := h
  exact ⟨next, curr, htl, lockInvAliveTrSpec_releaseProgress next curr τ hal⟩

theorem aliveFairLock_nextMonotone (tl : Val)
    (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ TicketLock.nextMonotone next τ := by
  obtain ⟨-, next, curr, htl, hal⟩ := h
  exact ⟨next, curr, htl, lockInvAliveTrSpec_nextMonotone next curr τ hal⟩

/-- Hence a lock that cannot be deleted is starvation free, with no hypothesis about `next`. -/
theorem aliveFairLock_starvationFree (tl : Val)
    (τ : Trace (EventCfg Exp State Empty)) (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ TicketLock.starvationFree next curr τ := by
  obtain ⟨-, next, curr, htl, hal⟩ := h
  exact ⟨next, curr, htl, TicketLock.releaseProgress_starvationFree next curr τ
    (lockInvAliveTrSpec_releaseProgress next curr τ hal)
    (lockInvAliveTrSpec_nextMonotone next curr τ hal)⟩

end Trace

end Lantana.HeapLang.Examples.TicketLockMono
