/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock
public import Lantana.Budget.HeapLang.ProofMode
public import Lantana.Budget.Core.Ranks

/-! # A ticket lock that can be deleted, with units

The specifications `init_spec`, `release_spec`, `delete_spec` and `acquire_spec` of
`Lantana.HeapLang.Examples.TicketLock` with `Budget.unit` in place of a measure.  The next owner's
unlock obligation holds one unit of fuel (`nextOwner`), so the lock invariant and `isFairLock` are
restated, and `acquire` returns one unit at the lock's layer.  The loop of `acquire` is a clock on
the tickets ahead whose passes are waits for the holder; the waiting container has its own gas.
See `docs/budget.md`, §8. -/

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

/-! ## Specifications -/

/-- The depth of `init`: it calls nothing. -/
abbrev initDepth : Depth := Depth.above []

/-- The depth of `release`: it calls nothing. -/
abbrev releaseDepth : Depth := Depth.above []

/-- The depth of `delete`: it calls nothing. -/
abbrev deleteDepth : Depth := Depth.above []

/-- The depth of `acquire`: it calls nothing. -/
abbrev acquireDepth : Depth := Depth.above []

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx]

/-- `init`, for a lock that keeps `next` by any `X`: the caller gets `next ↦ 0` and gives
`X.own next 0` to make the lock. -/
theorem init_spec_with (L : Layer) (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (E : CoPset) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&init) #()) @ i; E
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(&tl) ∗
        thCarriers i G ∗ (γ ↪LOCK_AL) ∗ (γ ↪LOCK_CF ℓ) ∗ ∃ next : Loc, next ↦ some (vz 0) ∗
        (∀ (X : NextCell GF) (E₁ : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          X.own next 0 -∗ R -∗ |={E₁}=>m isFairLockWith X tl γ R) }}} := by
  iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_step
  lwp_expr_simp
  lwp_bind hl(ref(#0)) HT
  gas_fuel HF1
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %curr ⟨HT, ⟨HG, -⟩, Hcurr, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_bind hl(ref(#0)) HT
  gas_fuel HF1
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %next ⟨HT, ⟨HG, -⟩, Hnext, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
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

theorem init_spec (L : Layer) (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (E : CoPset) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&init) #()) @ i; E
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(&tl) ∗
        thCarriers i G ∗ (γ ↪LOCK_AL) ∗ (γ ↪LOCK_CF ℓ) ∗
        (∀ (E₁ : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E₁}=>m isFairLock tl γ R) }}} := by
  iintro %Φ !> Hpre HΦ
  iapply init_spec_with L ℓ i G E C $$ Hpre
  iintro %tl %γ ⟨HT, HG, AL, CF, %next, Hnext, Hmk⟩
  iapply HΦ $$ %tl %γ
  iframe HT HG AL CF
  iintro %E₁ %R %r %hR HR
  unfold isFairLock
  iapply Hmk $$ %NextCell.pointsTo %E₁ %R %r %hR Hnext HR

theorem release_spec_with (X : NextCell GF) (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId)
    (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken γ κu ∗ R ∗
          (γ ↪LOCK_AL{dq}) ∗ isFairLockWith X tl γ R }}}
        hl(v(&release) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ (γ ↪LOCK_AL{dq}) }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, %hκu, Kku, LT, HR, AL, #IFL⟩ HΦ
  imod Budget.enter $$ HB with HGas
  rw [lockToken_unfold]
  icases LT with ⟨%c, GV, #GMEtku, #GMEo⟩
  unfold isFairLockWith
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold release
  gas_step
  imod lockToken_exchange E hE γ curr R κu c $$ ITK GV GMEo with ⟨PtrCurr0, GEku⟩
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  gas_fuel HF1
  iapply lwp_load (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  lwp_expr_simp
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
  gas_fuel HF1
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
  · imod Hclose $$ [Next PtrCurr GMAt GMAo HMt PtrCurr34 HR] with -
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
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((Domt (c + 1 + 1)).mpr ⟨by omega, by omega⟩)
    icases (BigSepM.bigSepM_delete hv).mp $$ HMt with ⟨Ht2, HMt⟩
    iunfold ticketSt at Ht2
    icases Ht2 with (⟨%κ', %h, -⟩ | %h | ⟨%g, %ℓ1, %μ, %h, GMEt1, GMEo2, #CFl1, Gg1, #Wg1⟩)
    · iexfalso
      ipureintro
      omega
    · iexfalso
      ipureintro
      omega
    imod untilI_alloc (E := E \ ↑invN) (.obl g) ∅ ∅ ℓ1 1 $$ [] Gg1 [] with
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

theorem release_spec (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId)
    (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken γ κu ∗ R ∗
          (γ ↪LOCK_AL{dq}) ∗ isFairLock tl γ R }}}
        hl(v(&release) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ (γ ↪LOCK_AL{dq}) }}} :=
  release_spec_with .pointsTo L i G tl γ dq R κu E hE C

theorem delete_spec_with (X : NextCell GF) (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId) (E : CoPset)
    (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&delete) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L deleteDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken γ κu ∗ R ∗
          (γ ↪LOCK_AL) ∗ isFairLockWith X tl γ R }}}
        hl(v(&delete) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ R }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, %hκu, Kku, LT, HR, AL, #IFL⟩ HΦ
  imod Budget.enter $$ HB with HGas
  rw [lockToken_unfold]
  icases LT with ⟨%c, GV, #GMEtku, #GMEo⟩
  unfold isFairLockWith
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold delete
  gas_step
  imod lockToken_exchange E hE γ curr R κu c $$ ITK GV GMEo with ⟨PtrCurr0, GEku⟩
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  gas_fuel HF1
  iapply lwp_load (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  lwp_expr_simp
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
  gas_fuel HF1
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
  imod Hclose $$ [AL] with -
  · iunfold lockInv
    ileft
    unfold ownAlive
    iexact AL
  imodintro
  ihave PtrCurr := (pointsTo_quarters curr _).mpr $$ [PtrCurr PtrCurr34]
  · iframe
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  lwp_bind hl(free(#next)) HT
  gas_fuel HF1
  imod X.free E next n hE $$ Next with ⟨PtrNext, CloseNext⟩
  iapply lwp_free (G := G.erase κu) (R := ∅) $$ [HT HG HF1 PtrNext]
  · iframe HT PtrNext
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrNext⟩
  imod CloseNext $$ PtrNext with -
  imodintro
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_fuel HF1
  iapply lwp_free (G := G.erase κu) (R := ∅) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, -⟩
  iapply HΦ
  iframe

theorem delete_spec (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId) (E : CoPset)
    (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&delete) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L deleteDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken γ κu ∗ R ∗
          (γ ↪LOCK_AL) ∗ isFairLock tl γ R }}}
        hl(v(&delete) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ R }}} :=
  delete_spec_with .pointsTo L i G tl γ R κu E hE C

end Specs

/-! ## Acquire

The thread waits in a container `gu` at the lock's layer, which is in its bill.  The container is
created with the fuel of `containerCost` at its own layer, so the gas of the caller's bill `G` and
the gas of `gu` pay the bill `G.insert gu`. -/

/-- The cost of one pass of the loop of `acquire`: the gas of its body. -/
abbrev passCost : Budget.Cost := .gas (Depth.inner [])

/-- The fuel of a container: the gas of the rest of the pass in which it is created, and the gas
of the next pass. -/
abbrev containerCost : Budget.Cost := .seq passCost passCost

/-- The cost of `acquire` for the caller's bill: the gas of the code before the loop, the gas of
the first pass, and a wait for each holder ahead. -/
abbrev acquireCost : Budget.Cost := .seq passCost (.seq passCost (.loop (.wait passCost)))

section Acquire
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx]

/-- The end of `acquire`, once the loop has returned: the unlock obligation `κu` moves up from the
container `gu` to the thread, `gu` is discharged, and the lock token is taken from its
invariant. -/
theorem acquire_end (i : ThreadId) (G : OblIds) (γ : TicketLockName) (dq₁ dq₂ : DFrac)
    (ℓ : Layer) (R : IProp GF) {r : GF.I} [HasRank R r] (E : CoPset) (hE : ↑ticketLockN ⊆ E)
    (C : List ECtxItem) (Φ : Val → IProp GF) (curr : Loc) (my : Int) (gu κu : OblId)
    (hgu : gu ∉ G) :
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) -∗
      (γ.γo ↪◯MAP[my + 1]{.discard} some κu) -∗
      acqPost Φ i C G γ dq₁ dq₂ ℓ 1 R -∗ (γ ↪LOCK_AL{dq₁}) -∗ (γ ↪LOCK_CF{dq₂} ℓ) -∗
      thKids i (G.insert gu) -∗ thCarriers i (G.insert gu) -∗
      oblKids gu {κu} -∗ Obl.assigned gu 1 -∗ oblKids κu ∅ -∗ Obl.fuel κu ℓ 1 -∗
      curr ↦{.own q34} some (vz my) -∗ R -∗
      finallyI eventuallyN κu (1 : Qp).half (released curr my R) -∗
      threadExpr i C hl(#()) -∗ lWP hl(#()) @ i; E {{ Φ }} := by
  iintro #ITK #GMEt #GMEo HΦ AL CF HK HG Kgu Agu Kk Of PtrCurr0 HR HE0 HT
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
  icases ghost_var_halves _ _ $$ GV with ⟨GV, GV0⟩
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

/-- The loop of `acquire` when its ticket is served and the thread has `curr`'s part: one pass,
with a gas of the bill `G` and a gas of the container `gu`. -/
theorem acquire_mine (L : Layer) (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I} [HasRank R r] (E : CoPset)
    (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) (Φ : Val → IProp GF) (curr : Loc) (my : Int)
    (gu κu : OblId) (hgu : gu ∉ G) :
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) -∗
      (γ.γo ↪◯MAP[my + 1]{.discard} some κu) -∗
      acqPost Φ i C G γ dq₁ dq₂ ℓ 1 R -∗ (γ ↪LOCK_AL{dq₁}) -∗ (γ ↪LOCK_CF{dq₂} ℓ) -∗
      thKids i (G.insert gu) -∗ thCarriers i (G.insert gu) -∗
      Budget.gas G L (Depth.inner []) ℵ -∗ Budget.gas {gu} ℓ (Depth.inner []) ℵ -∗
      oblKids gu {κu} -∗ Obl.assigned gu 1 -∗ oblKids κu ∅ -∗ Obl.fuel κu ℓ 1 -∗
      curr ↦{.own q34} some (vz my) -∗ R -∗
      finallyI eventuallyN κu (1 : Qp).half (released curr my R) -∗
      threadExpr i C hl(v(&(loopV curr my)) #()) -∗
      lWP hl(v(&(loopV curr my)) #()) @ i; E {{ Φ }} := by
  iintro #ITK #GMEt #GMEo HΦ AL CF HK HG HGas HGu Kgu Agu Kk Of PtrCurr0 HR HE0 HT
  gas_step
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  gas_fuel HF1
  iapply lwp_load (G := G.insert gu) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  rw [show (vz my == vz my) = true from beq_self_eq_true _]
  gas_step
  iapply acquire_end i G γ dq₁ dq₂ ℓ R E hE C Φ curr my gu κu hgu $$ ITK GMEt GMEo HΦ AL CF HK
    HG Kgu Agu Kk Of PtrCurr0 HR HE0 HT

/-- The loop of `acquire` for the ticket `my + 1`, from any container `gu` at the lock's layer
`ℓ`, with a clock at the number `ν` of tickets ahead and a gas of the bill and of the
container. -/
def acqLoop (L : Layer) (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF) (E : CoPset) (C : List ECtxItem)
    (Φ : Val → IProp GF) (curr : Loc) (my : Int) (ν : Nat) : IProp GF :=
  iprop(∀ gu : OblId, ⌜gu ∉ G⌝ -∗ Wit.layer gu ℓ -∗ acqPost Φ i C G γ dq₁ dq₂ ℓ 1 R -∗
    (γ ↪LOCK_AL{dq₁}) -∗ (γ ↪LOCK_CF{dq₂} ℓ) -∗
    Budget.clock G L (.wait passCost) Nat.lt_wfRel.wf ν -∗ Obl.assigned gu 1 -∗
    (γ.γt ↪◯MAP[my + 1]{.own (1 : Qp).half} (some (gu, ℓ, 1) : TicketInfo)) -∗
    thKids i (G.insert gu) -∗ thCarriers i (G.insert gu) -∗
    Budget.gas G L (Depth.inner []) ℵ -∗ Budget.gas {gu} ℓ (Depth.inner []) ℵ -∗
    threadExpr i C hl(v(&(loopV curr my)) #()) -∗
    lWP hl(v(&(loopV curr my)) #()) @ i; E {{ Φ }})

/-- The loop of `acquire`, `ν` tickets after the holder of ticket `prev + 1`, whose unlock
obligation is `κ` at layer `ℓ₀`: the wait for `κ` runs the loop. -/
def AcqLoopSpec (X : NextCell GF) (L : Layer) (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I} [HasRank R r] (E : CoPset)
    (C : List ECtxItem) (Φ : Val → IProp GF) (next curr : Loc) (my : Int) (ν : Nat) : Prop :=
  ∀ (prev : Int) (κ : OblId) (ℓ₀ : Layer), ν = (my - prev).toNat → prev < my → ℓ₀ ≤ ℓ →
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) invN
        (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) -∗
      alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      layerLb γ.γc ℓ -∗ layerLb γ.γc ℓ₀ -∗ Wit.layer κ ℓ₀ -∗
      (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) -∗ Budget.paid G L (.wait passCost) -∗
      acqLoop L i G γ dq₁ dq₂ ℓ R E C Φ curr my ν

/-- A pass of the loop of `acquire`, in the wait for the holder's unlock obligation `κ`: the pass
of the wait pays the gas of the bill in the next pass. -/
theorem acquire_loop_inner (X : NextCell GF) (L : Layer) (i : ThreadId) (G : OblIds)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I} [HasRank R r]
    (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) (Φ : Val → IProp GF)
    (next curr : Loc) (my : Int) (ν : Nat) (prev : Int) (κ : OblId) (ℓ₀ : Layer)
    (hν : ν = (my - prev).toNat) (hprev : prev < my)
    (IH : ∀ ν' < ν, AcqLoopSpec X L i G γ dq₁ dq₂ ℓ R E C Φ next curr my ν') :
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) invN
        (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) -∗
      alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      layerLb γ.γc ℓ -∗ layerLb γ.γc ℓ₀ -∗ Wit.layer κ ℓ₀ -∗
      (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) -∗
      (Wit.cred κ 1 ==∗ acqLoop L i G γ dq₁ dq₂ ℓ R E C Φ curr my ν) -∗
      Budget.paid G L passCost -∗ acqLoop L i G γ dq₁ dq₂ ℓ R E C Φ curr my ν := by
  unfold acqLoop
  iintro #INV #ITK #CFl #CFl0 #Wl0 #GMEo0 IHw HP %gu %hgu #Wgu HΦ AL CF Clk Agu GMEt0 HK HG HGas
    HGu HT
  gas_step
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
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
  gas_fuel HF1
  iapply lwp_load (G := G.insert gu) (R := {κ}) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_wit _ _ κ ℓ₀ $$ HG HF1 Wl0
  iintro ⟨HT, ⟨HG, HW⟩, PtrCurr⟩
  ihave Wc := Wit.creds_singleton κ $$ HW
  ihave %hlt := ghost_map_lookup $$ GMAt GMEt0
  have hmy := (Domt (my + 1)).mp (by simp [hlt])
  by_cases hc : c = my
  · obtain rfl : my = c := hc.symm
    iunfold holderSt at Hc
    icases Hc with (⟨%h, -⟩ | ⟨%hcn', %ℓ₁, %κu, #CFl1, #Wl1, #GMEo1, HE0, (Hn | #GMEt1)⟩)
    · iexfalso
      ipureintro
      omega
    · iunfold nextOwner at Hn
      icases Hn with ⟨%g, %μ, GMEt1, HE, Gg, Kk, Of, PtrCurr0, HR⟩
      icases ghost_map_elem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h⟩
      · iframe
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₁ ∧ (1 : Measure) = μ := by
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
      gas_step
      rw [show (vz my == vz my) = true from beq_self_eq_true _]
      gas_step
      iapply acquire_end i G γ dq₁ dq₂ ℓ R E hE C Φ curr my gu κu hgu $$ ITK GMEt GMEo1 HΦ AL
        CF HK HG Gg Agu Kk Of PtrCurr0 HR HE HT
    · iexfalso
      ihave %h := ghost_map_elem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, 1)) $$ [GMEt0]
      · iframe GMEt1 GMEt0
      simp at h
  · icases (BigSepM.bigSepM_delete hlt).mp $$ HMt with ⟨Ht, HMt⟩
    iunfold ticketSt at Ht
    icases Ht with (⟨%κ', %h, #H1, -⟩ | %h | ⟨%g, %ℓ', %μ, %h, GMEt1, GMEo1, -, Kg, -⟩)
    · iexfalso
      ihave %h := ghost_map_elem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, 1)) $$ [GMEt0]
      · iframe H1 GMEt0
      simp at h
    · iexfalso
      ipureintro
      omega
    icases ghost_map_elem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h'⟩
    · iframe
    obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ' ∧ (1 : Measure) = μ := by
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
    iclear HGu
    imod Budget.new_paid (E \ ↑invN) (.thread i) G G ℓ containerCost $$ [] HK HG with
      ⟨%gu', %hgu', HK, HG, Kgu', Agu', -, Fgu', #Wgu'⟩
    · iapply Par.le_thread
    icases (Budget.paid_seq _ _).1 $$ Fgu' with ⟨HGu, HPu⟩
    ihave HGu := (Budget.paid_gas _).1 $$ HGu
    imod ghost_map_update (some (gu', ℓ, 1) : TicketInfo) $$ GMAt GMEt with ⟨GMAt, GMEt⟩
    icases ghost_map_elem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    have hDomt' := dom_insert_same Domt hmy (some (gu', ℓ, 1) : TicketInfo)
    have hne : (vz c == vz my) = false := by simpa [vz] using hc
    icases Wc with (Wc | #Dκ)
    · imod Hclose $$ [Next PtrCurr GMAt GMAo HMt Hc GMEt GMEo1 Kgu'] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, 1) : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo Hc
        isplitr
        · ipureintro
          exact ⟨hDomt', Domo, hc0, hcn⟩
        iapply BigSepM.bigSepM_insert_delete.mpr
        iframe HMt
        iunfold ticketSt
        iright
        iright
        iexists gu', ℓ, 1
        iframe GMEt GMEo1 CFl Kgu' Wgu'
        ipureintro
        omega
      imodintro
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_expr_simp
      gas_step
      rw [hne]
      gas_step
      lwp_expr_simp
      imod IHw $$ Wc with HQ
      ihave HP := (Budget.paid_gas _).1 $$ HP
      ihave HPu := (Budget.paid_gas _).1 $$ HPu
      iapply HQ $$ %gu' %hgu' Wgu' HΦ AL CF Clk Agu' GMEt0 HK HG HP HPu HT
    · iunfold holderSt at Hc
      icases Hc with (⟨%h2, -⟩ | ⟨%hcn', %ℓ₁, %κ₁, #CFl1, #Wl1, #GMEo1', HE1, Hn1⟩)
      · iexfalso
        ipureintro
        omega
      by_cases hpc' : prev = c
      · iexfalso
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
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, 1) : TicketInfo), obls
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
          iexists gu', ℓ, 1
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
      gas_step
      rw [hne]
      gas_step
      lwp_expr_simp
      have hν' : (my - c).toNat < ν := by omega
      imod Budget.clock_tick _ Nat.lt_wfRel.wf hν' $$ Clk with ⟨Clk, HW⟩
      icases ownLayer_lb_le γ dq₂ ℓ ℓ₁ $$ CF CFl1 with ⟨%hℓ₁, CF⟩
      ihave HQ := IH _ hν' c κ₁ ℓ₁ rfl (by omega) hℓ₁ $$ INV ITK CFl CFl1 Wl1 GMEo1' HW
      iunfold acqLoop at HQ
      ihave HP := (Budget.paid_gas _).1 $$ HP
      ihave HPu := (Budget.paid_gas _).1 $$ HPu
      iapply HQ $$ %gu' %hgu' Wgu' HΦ AL CF Clk Agu' GMEt0 HK HG HP HPu HT

/-- The loop of `acquire`, by induction on the number of tickets ahead: for each holder, a wait
for its unlock obligation. -/
theorem acquire_loop (X : NextCell GF) (L : Layer) (i : ThreadId) (G : OblIds)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : IProp GF) {r : GF.I}
    [HasRank R r]
    (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) (Φ : Val → IProp GF)
    (next curr : Loc) (my : Int) (ν : Nat) :
    AcqLoopSpec X L i G γ dq₁ dq₂ ℓ R E C Φ next curr my ν := by
  induction ν using Nat.strongRecOn with
  | _ ν IH =>
    intro prev κ ℓ₀ hν hprev hℓ₀
    iintro #INV #ITK #CFl #CFl0 #Wl0 #GMEo0 HW
    unfold acqLoop
    iintro %gu %hgu #Wgu HΦ AL CF Clk Agu GMEt0 HK HG HGas HGu HT
    imod Budget.paid_wait_ind κ (Ordinals.Ordinal.lt_of_le_of_lt hℓ₀ h)
      (acqLoop L i G γ dq₁ dq₂ ℓ R E C Φ curr my ν) $$ HW Wl0 [] with HQ
    · imodintro
      iintro IHw
      imodintro
      iintro HP
      iapply acquire_loop_inner X L i G γ dq₁ dq₂ ℓ R E hE C Φ next curr my ν prev κ ℓ₀ hν hprev
        IH $$ INV ITK CFl CFl0 Wl0 GMEo0 IHw HP
    iunfold acqLoop at HQ
    iapply HQ $$ %gu %hgu Wgu HΦ AL CF Clk Agu GMEt0 HK HG HGas HGu HT

/-- `acquire` is fair for funds above the lock's layer; it returns the unlock obligation with one
unit of fuel at that layer. -/
theorem acquire_spec_with (X : NextCell GF) (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : IProp GF) {r : GF.I}
    [HasRank R r] (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L acquireDepth ∗ (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗
          isFairLockWith X tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i; E
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ 1 ∗
        (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, AL, CF, #IFL⟩ HΦ
  imod Budget.pay acquireCost
    ⟨Depth.inner_lt_above [], Depth.inner_lt_above [], Depth.inner_lt_above []⟩ $$ HB with HP
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HGas, HP⟩
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HP, HL⟩
  ihave HGas := (Budget.paid_gas _).1 $$ HGas
  unfold isFairLockWith
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold acquire
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  lwp_bind hl(faa(#next, #1)) HT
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
  gas_fuel HF1
  imod X.faa E next n hE $$ Next with ⟨PtrNext, CloseNext⟩
  iapply lwp_faa (G := G) (R := ∅) $$ [HT HG HF1 PtrNext]
  · iframe HT PtrNext
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrNext⟩
  imod CloseNext $$ PtrNext with Next
  imodintro
  imod Budget.new_paid (E \ ↑invN) (.thread i) G G ℓ containerCost $$ [] HK HG with
    ⟨%gu, %hgu, HK, HG, Kgu, Agu, -, Fgu, #Wgu⟩
  · iapply Par.le_thread
  icases (Budget.paid_seq _ _).1 $$ Fgu with ⟨HGu, HPu⟩
  ihave HGu := (Budget.paid_gas _).1 $$ HGu
  icases ownLayer_lb γ dq₂ ℓ $$ CF with ⟨CF, #CFl⟩
  iunfold holderSt at Hc
  icases Hc with (⟨%hcn', PtrCurr0, HR⟩ | ⟨%hcn', Hc⟩)
  · subst hcn'
    imod untilI_alloc (E := E \ ↑invN) (.obl gu) ∅ ∅ ℓ 1 $$ [] Kgu [] with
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
    gas_step
    lwp_expr_simp
    gas_step
    lwp_expr_simp
    gas_step
    lwp_expr_simp
    ihave HP := (Budget.paid_gas _).1 $$ HP
    ihave HPu := (Budget.paid_gas _).1 $$ HPu
    iapply acquire_mine L i G γ dq₁ dq₂ ℓ R E hE C Φ curr c gu κu hgu $$ ITK GMEt GMEo HΦ AL
      CF HK HG HP HPu [Kgu] Agu Kk Of PtrCurr0 HR [HU2] HT
    · iapply Par.kids_congr _ $$ Kgu
      intro z
      simp
    · iunfold finallyI
      iexact HU2
  · obtain ⟨hft, Domt'⟩ := dom_insert_succ Domt (by omega) (some (gu, ℓ, 1) : TicketInfo)
    obtain ⟨hfo, Domo'⟩ := dom_insert_succ Domo (by omega) (none : Option OblId)
    imod ghost_map_insert (n + 1) (some (gu, ℓ, 1) : TicketInfo) hft $$ GMAt with ⟨GMAt, GMEt⟩
    icases ghost_map_elem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    imod ghost_map_insert (n + 1) (none : Option OblId) hfo $$ GMAo with ⟨GMAo, GMEo⟩
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt Hc GMEt GMEo Kgu] with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists n + 1, c, insert tickets (n + 1) (some (gu, ℓ, 1) : TicketInfo),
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
        iexists gu, ℓ, 1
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
    gas_step
    lwp_expr_simp
    gas_step
    lwp_expr_simp
    gas_step
    lwp_expr_simp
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
    · obtain rfl := hmine
      icases Hn with (Hn | #GMEt1)
      rotate_left
      · iexfalso
        ihave %h := ghost_map_elem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, 1)) $$
          [GMEt0]
        · iframe GMEt1 GMEt0
        simp at h
      iunfold nextOwner at Hn
      icases Hn with ⟨%g, %μ, GMEt1, HE, Gg, Kk, Of, PtrCurr0, HR⟩
      icases ghost_map_elem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h⟩
      · iframe
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₀ ∧ (1 : Measure) = μ := by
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
      ihave HP := (Budget.paid_gas _).1 $$ HP
      ihave HPu := (Budget.paid_gas _).1 $$ HPu
      iapply acquire_mine L i G γ dq₁ dq₂ ℓ R E hE C Φ curr n gu κ hgu $$ ITK GMEt GMEo0 HΦ AL
        CF HK HG HP HPu Gg Agu Kk Of PtrCurr0 HR HE HT
    · have hlt' : c' < n := by omega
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
      imod Budget.paid_loop _ Nat.lt_wfRel.wf (n - c').toNat $$ HL with ⟨Clk, HW⟩
      ihave HQ := acquire_loop X L i G γ dq₁ dq₂ ℓ h R E hE C Φ next curr n ((n - c').toNat) c'
        κ ℓ₀ rfl hlt' hℓ₀ $$ INV ITK CFl CFl0 Wl0 GMEo0 HW
      iunfold acqLoop at HQ
      ihave HP := (Budget.paid_gas _).1 $$ HP
      ihave HPu := (Budget.paid_gas _).1 $$ HPu
      iapply HQ $$ %gu %hgu Wgu HΦ AL CF Clk Agu GMEt0 HK HG HP HPu HT

theorem acquire_spec (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : IProp GF) {r : GF.I}
    [HasRank R r] (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L acquireDepth ∗ (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗
          isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i; E
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ 1 ∗
        (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R }}} :=
  acquire_spec_with .pointsTo L i G tl γ dq₁ dq₂ ℓ h R E hE C

end Acquire

/-! ## Temporal guarantees

The guarantees of `Lantana.HeapLang.Examples.TicketLock`, for the invariants of this file. -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLockG GF] [FairChoices Idx]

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

end Lantana.HeapLang.Examples.TicketLock.Budgeted
