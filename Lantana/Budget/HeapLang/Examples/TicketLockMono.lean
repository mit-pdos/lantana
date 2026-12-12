/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLockMono
public import Lantana.Budget.HeapLang.Examples.TicketLock

/-! # The ticket lock whose `next` never decreases, with units

The specifications `init_spec`, `release_spec`, `delete_spec` and `acquire_spec` of
`Lantana.HeapLang.Examples.TicketLockMono` with `Budget.unit` in place of a measure.  The lock
invariant holds the holder's part of `TicketLock.Budgeted`, so it, `isFairLock` and their
guarantees are restated; `acquire` is that of `TicketLock.Budgeted` with the mono cell.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLockMono.Budgeted

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.TicketLock (vz vLock ticketLockN invN eventuallyN tokenN TicketInfo
  TMap q14)
open Lantana.HeapLang.Examples.TicketLock.Budgeted (initDepth releaseDepth deleteDepth acquireDepth)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

attribute [local instance high] rankEq_max_one_succ

/-! ## The invariants -/

section Invariant
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLockMonoG GF]
  [FairChoices Idx]

/-- The alive branch of the lock invariant: `TicketLock.Budgeted.lockInvAlive` with half of
`next ↦ n` and the registration of the mono cell for `n`. -/
def lockInvAlive (γt γo γc γm : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] : IProp GF :=
  iprop(∃ (n c : Int) (tickets : TMap TicketInfo) (obls : TMap (Option OblId)),
    next ↦{.own (1 : Qp).half} some (vz n) ∗ nextGe γm next n ∗
    curr ↦{.own q14} some (vz c) ∗ (γt ↪●PMAP tickets) ∗ (γo ↪●MAP obls) ∗
    ⌜(∀ t, (get? tickets t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧
      (∀ t, (get? obls t).isSome ↔ 0 ≤ t ∧ t ≤ n) ∧ 0 ≤ c ∧ c ≤ n⌝ ∗
    ([∗map] t ↦ _x ∈ tickets, TicketLock.ticketSt γt γo γc c n t) ∗
    TicketLock.Budgeted.holderSt γt γo γc curr R c n)

instance lockInvAlive_hasRank (γt γo γc γm : GName) (next curr : Loc) (R : IProp GF)
    {r : GF.I} [HasRank R r] :
    HasRank (lockInvAlive γt γo γc γm next curr R) (Rank.succ r) := by
  unfold lockInvAlive; infer_instance

/-- The lock invariant: deleted (the full alive token), or alive. -/
def lockInv (γt γo γc γa γm : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] : IProp GF :=
  iprop((γa ↪VAR ()) ∨ lockInvAlive γt γo γc γm next curr R)

instance lockInv_hasRank (γt γo γc γa γm : GName) (next curr : Loc) (R : IProp GF)
    {r : GF.I} [HasRank R r] :
    HasRank (lockInv γt γo γc γa γm next curr R) (Rank.succ r) := by
  unfold lockInv; infer_instance

/-- The ticket lock `tl` with ghost names `γ`, protecting `R`. -/
def isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  iprop(∃ next curr : Loc, ⌜tl = vLock next curr⌝ ∗
    alwaysI invN (lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R) ∗
    alwaysI tokenN (TicketLock.lockTokenInv γ.γo γ.γk curr R))

instance isFairLock_hasRank (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : HasRank (isFairLock tl γ R) (Rank.succ (Rank.succ r)) := by
  unfold isFairLock; infer_instance

/-- A lock that cannot be deleted (its holder keeps `γ ↪LOCK_AL{.discard}`): the lock invariant
is registered under its alive branch, so that the trace sees it. -/
def isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    IProp GF :=
  iprop(isFairLock tl γ R ∗ ∃ next curr : Loc, ⌜tl = vLock next curr⌝ ∗
    alwaysIAs (Expr := Exp) (State := State) invN (lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R)
      (lockInvAlive γ.γt γ.γo γ.γc γ.γm next curr R))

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
    [HasRank R r] : isFairLockAlive (GF := GF) tl γ R ⊢ isFairLock tl γ R := by
  unfold isFairLockAlive
  iintro ⟨H, -⟩
  iexact H

end Invariant

/-! ## Specifications -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLockMonoG GF] [FairChoices Idx]

theorem init_spec (L : Layer) (ℓ : Layer) (i : ThreadId) (G : OblIds) (E : CoPset)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
        hl(v(&TicketLock.init) #()) @ i; E
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(&tl) ∗
        thCarriers i G ∗ (γ ↪LOCK_AL) ∗ (γ ↪LOCK_CF ℓ) ∗
        (∀ (E₁ : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E₁}=>m isFairLock tl γ R) }}} := by
  iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold TicketLock.init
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
  imod ghostMapP_alloc (PROP := IProp GF) (K := Int) (V := TicketInfo) (H := TMap)
    ({[0 := none]} : TMap TicketInfo) with ⟨%γt, Ht, Hte⟩
  ihave Hte := BigSepM.bigSepM_singleton.mp $$ Hte
  imod ghostMapPElem_persist $$ Hte with #Hte
  imod ghost_map_alloc (G := GF.G) (K := Int) (V := Option OblId) (H := TMap)
    ({[0 := some κu]} : TMap (Option OblId)) with ⟨%γo, Ho, Hoe⟩
  ihave Hoe := BigSepM.bigSepM_singleton.mp $$ Hoe
  imod ghost_map_elem_persist $$ Hoe with #Hoe
  imod ghost_var_alloc (G := GF.G) () with ⟨%γa, Ha⟩
  imod ghost_var_alloc (G := GF.G) (0 : Int) with ⟨%γk, Hk⟩
  imod iOwn_alloc (E := TicketLock.TicketLockG.configG) (●AM[(· ≤ ·)] ℓ) AuthMra.auth_valid
    with ⟨%γc, Hc⟩
  imod MonoZ.own_alloc (G := GF.G) 0 (by omega) with ⟨%γm, Auth, #Lb⟩
  icases (pointsTo_halves next _).mp $$ Hnext with ⟨Hnext, Hnext0⟩
  icases (TicketLock.pointsTo_quarters curr _).mp $$ Hcurr with ⟨Hcurr, Hcurr34⟩
  iapply lwp_value'
  iapply HΦ $$ %(vLock next curr) %(⟨⟨γt, γo, γk, γc, γa⟩, γm⟩ : TicketLockName)
  iframe HT HG
  isplitl [Ha]
  · unfold TicketLock.ownAlive
    iexact Ha
  isplitl [Hc]
  · unfold TicketLock.ownLayer
    iexact Hc
  iintro %E₁ %R %r %hR HR
  imod nextGe_alloc E₁ γm next 0 $$ Lb [Hnext0 Auth] with #NG
  · iunfold monoInv
    iexists 0
    iframe Auth
    ileft
    iexact Hnext0
  imod alwaysI_alloc (E := E₁) (N := invN) (P := lockInv γt γo γc γa γm next curr R) $$
    [Hnext Hcurr Hcurr34 Ht Ho HR] with #HI
  · unfold lockInv lockInvAlive
    iright
    iexists 0, 0, ({[0 := none]} : TMap TicketInfo), ({[0 := some κu]} : TMap (Option OblId))
    iframe Hnext NG Hcurr Ht Ho
    isplitr
    · ipureintro
      refine ⟨fun t => ?_, fun t => ?_, by omega, by omega⟩ <;>
        · rw [LawfulPartialMap.get?_singleton]
          grind
    isplitl []
    · iapply BigSepM.bigSepM_singleton.mpr
      unfold TicketLock.ticketSt
      ileft
      iexists κu
      iframe Hte Hoe Dk
      ipureintro
      omega
    · unfold TicketLock.Budgeted.holderSt
      ileft
      iframe Hcurr34 HR
      ipureintro
      rfl
  imod alwaysI_alloc (E := E₁) (N := tokenN) (P := TicketLock.lockTokenInv γo γk curr R) $$ [Hk]
    with #HK
  · unfold TicketLock.lockTokenInv
    iexists 0
    ileft
    iexact Hk
  imodintro
  unfold isFairLock
  iexists next, curr
  isplitr
  · ipureintro
    rfl
  iframe HI HK

theorem release_spec (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId)
    (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.release) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          TicketLock.lockToken γ κu ∗ R ∗ (γ ↪LOCK_AL{dq}) ∗ isFairLock tl γ R }}}
        hl(v(&TicketLock.release) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ (γ ↪LOCK_AL{dq}) }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, %hκu, Kku, LT, HR, AL, #IFL⟩ HΦ
  imod Budget.enter $$ HB with HGas
  rw [TicketLock.lockToken_unfold]
  icases LT with ⟨%c, GV, #GMEtku, #GMEo⟩
  unfold isFairLock
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold TicketLock.release
  gas_step
  imod TicketLock.lockToken_exchange E hE γ curr R κu c $$ ITK GV GMEo with
    ⟨PtrCurr0, GEku⟩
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
    (P := lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R) (TicketLock.invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockInv at H
  icases H with (Hdel | H)
  · iexfalso
    iapply TicketLock.ownAlive_full_false $$ AL Hdel
  iunfold lockInvAlive at H
  icases H with ⟨%n, %c', %tickets, %obls, PtrNext, #NG, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩
  ihave %h := pointsTo_agree (l := curr) $$ [PtrCurr PtrCurr0]
  · iframe
  obtain rfl : c = c' := by simpa [vz] using h.symm
  ihave PtrCurr := (TicketLock.pointsTo_quarters curr _).mpr $$ [PtrCurr PtrCurr0]
  · iframe
  ihave %hlt := ghostMapP_lookup $$ GMAt GMEtku
  have hc1 := (Domt (c + 1)).mp (by simp [hlt])
  iunfold TicketLock.Budgeted.holderSt at Hc
  icases Hc with (⟨%hcn', -⟩ | ⟨%hcn', %ℓ0, %κ, #CFl, #Wl, #GMEo1, HE, -⟩)
  · iexfalso
    ipureintro
    omega
  ihave %h := ghost_map_elem_agree _ _ _ _ (some κu) (some κ) $$ [GMEo GMEo1]
  · iframe GMEo GMEo1
  cases h
  iunfold finallyI at GEku HE
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ GEku HE
  ihave HU := untilI_discharge (E := E \ ↑invN) (TicketLock.eventuallyN_subset hE) $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU with ⟨-, Hdis⟩
  gas_fuel HF1
  iapply lwp_store (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr⟩
  icases (TicketLock.pointsTo_quarters curr _).mp $$ PtrCurr with ⟨PtrCurr, PtrCurr34⟩
  imod Hdis $$ %(Parent.thread i) %G %hκu HK Kku [PtrCurr34 HR] %_ with H
  · isplitl [PtrCurr34]
    · iexact PtrCurr34
    · iexact HR
  imod H with ⟨⟨PtrCurr34, HR⟩, HK, #Dku⟩
  imod Th.carriers_erase_discharged _ i G κu $$ HG Dku with HG
  imodintro
  by_cases hn : n = c + 1
  · imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt PtrCurr34 HR] with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists n, c + 1, tickets, obls
      iframe PtrNext NG GMAt GMAo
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
        iapply TicketLock.ticketSt_release γ.γt γ.γo γ.γc κu t hc0 ht $$ GMEtku GMEo Dku H
      · iunfold TicketLock.Budgeted.holderSt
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
    iunfold TicketLock.ticketSt at Ht2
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
    imod ALLOC $$ %(E \ ↑invN) %eventuallyN %iprop(True) %(TicketLock.released curr (c + 1) R)
      %_ %_ %_ %inferInstance %inferInstance %inferInstance [] with HU1
    · ipureintro
      trivial
    icases untilI_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
      (Qp.half_add_half 1).symm $$ HU1 with ⟨HU1, HU2⟩
    imod ghost_map_update (some κu1) $$ GMAo GMEo2 with ⟨GMAo, GMEo2⟩
    imod ghost_map_elem_persist $$ GMEo2 with #GMEo2
    imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt PtrCurr34 HR GMEt1 HU1 HU2 Gg1 Kku1 OGF1]
      with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists n, c + 1, tickets, (insert obls (c + 1 + 1) (some κu1))
      iframe PtrNext NG GMAt GMAo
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
        · iunfold TicketLock.ticketSt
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
        iapply TicketLock.ticketSt_release γ.γt γ.γo γ.γc κu t hc0 ht $$ GMEtku GMEo Dku H
      · iunfold TicketLock.Budgeted.holderSt
        iright
        isplitr
        · ipureintro
          omega
        iexists ℓ1, κu1
        iunfold finallyI
        iframe CFl1 Wlku1 GMEo2 HU2
        ileft
        iunfold TicketLock.Budgeted.nextOwner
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

theorem delete_spec (L : Layer) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId) (E : CoPset)
    (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&TicketLock.delete) v(&tl)) ∗ thKids i G ∗
          thCarriers i G ∗ Budget.unit G L deleteDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗
          TicketLock.lockToken γ κu ∗ R ∗ (γ ↪LOCK_AL) ∗ isFairLock tl γ R }}}
        hl(v(&TicketLock.delete) v(&tl)) @ i; E
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) ∗ R }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, %hκu, Kku, LT, HR, AL, #IFL⟩ HΦ
  imod Budget.enter $$ HB with HGas
  rw [TicketLock.lockToken_unfold]
  icases LT with ⟨%c, GV, #GMEtku, #GMEo⟩
  unfold isFairLock
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold TicketLock.delete
  gas_step
  imod TicketLock.lockToken_exchange E hE γ curr R κu c $$ ITK GV GMEo with
    ⟨PtrCurr0, GEku⟩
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
    (P := lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R) (TicketLock.invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockInv at H
  icases H with (Hdel | H)
  · iexfalso
    iapply TicketLock.ownAlive_full_false $$ AL Hdel
  iunfold lockInvAlive at H
  icases H with ⟨%n, %c', %tickets, %obls, PtrNext, #NG, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩
  ihave %h := pointsTo_agree (l := curr) $$ [PtrCurr PtrCurr0]
  · iframe
  obtain rfl : c = c' := by simpa [vz] using h.symm
  ihave PtrCurr := (TicketLock.pointsTo_quarters curr _).mpr $$ [PtrCurr PtrCurr0]
  · iframe
  ihave %hlt := ghostMapP_lookup $$ GMAt GMEtku
  have hc1 := (Domt (c + 1)).mp (by simp [hlt])
  iunfold TicketLock.Budgeted.holderSt at Hc
  icases Hc with (⟨%hcn', -⟩ | ⟨%hcn', %ℓ0, %κ, #CFl, #Wl, #GMEo1, HE, -⟩)
  · iexfalso
    ipureintro
    omega
  ihave %h := ghost_map_elem_agree _ _ _ _ (some κu) (some κ) $$ [GMEo GMEo1]
  · iframe GMEo GMEo1
  cases h
  iunfold finallyI at GEku HE
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ GEku HE
  ihave HU := untilI_discharge (E := E \ ↑invN) (TicketLock.eventuallyN_subset hE) $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU with ⟨-, Hdis⟩
  gas_fuel HF1
  iapply lwp_store (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr⟩
  icases (TicketLock.pointsTo_quarters curr _).mp $$ PtrCurr with ⟨PtrCurr, PtrCurr34⟩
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
    unfold TicketLock.ownAlive
    iexact AL
  imodintro
  ihave PtrCurr := (TicketLock.pointsTo_quarters curr _).mpr $$ [PtrCurr PtrCurr34]
  · iframe
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  gas_step
  lwp_expr_simp
  lwp_bind hl(free(#next)) HT
  ihave Hacc := nextGe_acc (E := E) γ.γm next n (nclose_subseteq' _ hE) $$ NG
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨HJ, CloseJ⟩
  iclear Hacc
  iunfold monoInv at HJ
  icases HJ with ⟨%w, Auth, (PtrNext0 | Fr)⟩
  rotate_left
  · iexfalso
    ihave %h := pointsTo_agree (l := next) $$ [PtrNext Fr]
    · iframe
    simp at h
  ihave %h := pointsTo_agree (l := next) $$ [PtrNext PtrNext0]
  · iframe
  have hw : w = n := by simpa [vz] using h
  subst w
  ihave PtrNext := (pointsTo_halves next _).mpr $$ [PtrNext PtrNext0]
  · iframe
  gas_fuel HF1
  iapply lwp_free (G := G.erase κu) (R := ∅) $$ [HT HG HF1 PtrNext]
  · iframe HT PtrNext
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Fr⟩
  icases (pointsTo_halves next _).mp $$ Fr with ⟨Fr, -⟩
  imod CloseJ $$ [Auth Fr] with -
  · iunfold monoInv
    iexists n
    iframe Auth
    iright
    iexact Fr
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

end Specs

/-! ## Acquire

The pieces of `TicketLock.Budgeted` that do not open the lock invariant are reused: `acqLoop`,
`acquire_end`, `acquire_mine` and the costs.  The loop and `acquire_spec` are those of
`TicketLock.Budgeted` with the mono cell. -/

section Acquire
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLockMonoG GF] [FairChoices Idx]
open Lantana.HeapLang.Examples.TicketLock (lockTokenInv layerLb ticketSt ticketSt_obl
  ticketSt_waiting ownAlive_full_false tickets_update tickets_insert dom_insert_same dom_insert_succ
  ownLayer_lb ownLayer_lb_le released invN_subset lockToken)
open Lantana.HeapLang.Examples.TicketLock.Budgeted (holderSt holderSt_mono_n nextOwner acquire_mine
  acquire_end acqLoop passCost containerCost acquireCost)

/-- The loop of `acquire`, `ν` tickets after the holder of ticket `prev + 1`, whose unlock
obligation is `κ` at layer `ℓ₀`: the wait for `κ` runs the loop. -/
def AcqLoopSpec (L : Layer) (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I} [HasRank R r] (E : CoPset)
    (C : List ECtxItem) (Φ : Val → IProp GF) (next curr : Loc) (my : Int) (ν : Nat) : Prop :=
  ∀ (prev : Int) (κ : OblId) (ℓ₀ : Layer), ν = (my - prev).toNat → prev < my → ℓ₀ ≤ ℓ →
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) invN
        (lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R) -∗
      alwaysI (Expr := Exp) (State := State) tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      layerLb γ.γc ℓ -∗ layerLb γ.γc ℓ₀ -∗ Wit.layer κ ℓ₀ -∗
      (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) -∗ Budget.paid G L (.wait passCost) -∗
      acqLoop L i G γ dq₁ dq₂ ℓ R E C Φ curr my ν

/-- A pass of the loop of `acquire`, in the wait for the holder's unlock obligation `κ`: the pass
of the wait pays the gas of the bill in the next pass. -/
theorem acquire_loop_inner (L : Layer) (i : ThreadId) (G : OblIds)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I} [HasRank R r]
    (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) (Φ : Val → IProp GF)
    (next curr : Loc) (my : Int) (ν : Nat) (prev : Int) (κ : OblId) (ℓ₀ : Layer)
    (hν : ν = (my - prev).toNat) (hprev : prev < my)
    (IH : ∀ ν' < ν, AcqLoopSpec L i G γ dq₁ dq₂ ℓ R E C Φ next curr my ν') :
    ⊢@{IProp GF} alwaysI (Expr := Exp) (State := State) invN
        (lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R) -∗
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
    (P := lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R) (invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockInv at H
  icases H with (Hdel | H)
  · iexfalso
    iapply ownAlive_full_false $$ AL Hdel
  iunfold lockInvAlive at H
  icases H with ⟨%n, %c, %tickets, %obls, PtrNext, #NG, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩
  gas_fuel HF1
  iapply lwp_load (G := G.insert gu) (R := {κ}) $$ [HT HG HF1 PtrCurr]
  · iframe HT PtrCurr
    iapply stepPre_wit _ _ κ ℓ₀ $$ HG HF1 Wl0
  iintro ⟨HT, ⟨HG, HW⟩, PtrCurr⟩
  ihave Wc := Wit.creds_singleton κ $$ HW
  ihave %hlt := ghostMapP_lookup $$ GMAt GMEt0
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
      icases ghostMapPElem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h⟩
      · iframe
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₁ ∧ (1 : Measure) = μ := by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      imod ghostMapP_update (none : TicketInfo) $$ GMAt GMEt with ⟨GMAt, GMEt⟩
      imod ghostMapPElem_persist $$ GMEt with #GMEt
      imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt HE0] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n, my, insert tickets (my + 1) (none : TicketInfo), obls
        iframe PtrNext NG PtrCurr GMAt GMAo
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
      ihave %h := ghostMapPElem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, 1)) $$ [GMEt0]
      · iframe GMEt1 GMEt0
      simp at h
  · icases (BigSepM.bigSepM_delete hlt).mp $$ HMt with ⟨Ht, HMt⟩
    iunfold ticketSt at Ht
    icases Ht with (⟨%κ', %h, #H1, -⟩ | %h | ⟨%g, %ℓ', %μ, %h, GMEt1, GMEo1, -, Kg, -⟩)
    · iexfalso
      ihave %h := ghostMapPElem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, 1)) $$ [GMEt0]
      · iframe H1 GMEt0
      simp at h
    · iexfalso
      ipureintro
      omega
    icases ghostMapPElem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h'⟩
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
    imod ghostMapP_update (some (gu', ℓ, 1) : TicketInfo) $$ GMAt GMEt with ⟨GMAt, GMEt⟩
    icases ghostMapPElem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    have hDomt' := dom_insert_same Domt hmy (some (gu', ℓ, 1) : TicketInfo)
    have hne : (vz c == vz my) = false := by simpa [vz] using hc
    icases Wc with (Wc | #Dκ)
    · imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt Hc GMEt GMEo1 Kgu'] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, 1) : TicketInfo), obls
        iframe PtrNext NG PtrCurr GMAt GMAo Hc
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
      imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt HE1 Hn1 GMEt GMEo1 Kgu'] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, 1) : TicketInfo), obls
        iframe PtrNext NG PtrCurr GMAt GMAo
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
theorem acquire_loop (L : Layer) (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : IProp GF) {r : GF.I} [HasRank R r]
    (E : CoPset) (hE : ↑ticketLockN ⊆ E) (C : List ECtxItem) (Φ : Val → IProp GF)
    (next curr : Loc) (my : Int) (ν : Nat) :
    AcqLoopSpec L i G γ dq₁ dq₂ ℓ R E C Φ next curr my ν := by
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
      iapply acquire_loop_inner L i G γ dq₁ dq₂ ℓ R E hE C Φ next curr my ν prev κ ℓ₀ hν hprev
        IH $$ INV ITK CFl CFl0 Wl0 GMEo0 IHw HP
    iunfold acqLoop at HQ
    iapply HQ $$ %gu %hgu Wgu HΦ AL CF Clk Agu GMEt0 HK HG HGas HGu HT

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
        (γ ↪LOCK_AL{dq₁}) ∗ (γ ↪LOCK_CF{dq₂} ℓ) ∗ lockToken γ κu ∗ R }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, AL, CF, #IFL⟩ HΦ
  imod Budget.pay acquireCost
    ⟨Depth.inner_lt_above [], Depth.inner_lt_above [], Depth.inner_lt_above []⟩ $$ HB with HP
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HGas, HP⟩
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HP, HL⟩
  ihave HGas := (Budget.paid_gas _).1 $$ HGas
  unfold isFairLock
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold TicketLock.acquire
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
    (P := lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R) (invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨H, Hclose⟩
  iclear Hacc
  iunfold lockInv at H
  icases H with (Hdel | H)
  · iexfalso
    iapply ownAlive_full_false $$ AL Hdel
  iunfold lockInvAlive at H
  icases H with ⟨%n, %c, %tickets, %obls, PtrNext, #NG, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩
  ihave Hacc := nextGe_acc (E := E \ ↑invN) γ.γm next n (monoN_subset hE) $$ NG
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨HJ, CloseJ⟩
  iclear Hacc
  iunfold monoInv at HJ
  icases HJ with ⟨%w, Auth, (PtrNext0 | Fr)⟩
  rotate_left
  · iexfalso
    ihave %h := pointsTo_agree (l := next) $$ [PtrNext Fr]
    · iframe
    simp at h
  ihave %hnext := pointsTo_agree (l := next) $$ [PtrNext PtrNext0]
  · iframe
  have hw : w = n := by simpa [vz] using hnext
  subst w
  ihave PtrNext := (pointsTo_halves next _).mpr $$ [PtrNext PtrNext0]
  · iframe
  gas_fuel HF1
  iapply lwp_faa (G := G) (R := ∅) $$ [HT HG HF1 PtrNext]
  · iframe HT PtrNext
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrNext⟩
  icases (pointsTo_halves next _).mp $$ PtrNext with ⟨PtrNext, PtrNext0⟩
  imod MonoZ.own_update γ.γm n (n + 1) (by omega) $$ Auth with ⟨Auth, #Lb⟩
  imod CloseJ $$ [Auth PtrNext0] with -
  · iunfold monoInv
    iexists n + 1
    iframe Auth
    ileft
    iexact PtrNext0
  imodintro
  imod nextGe_register (E \ ↑invN) γ.γm next (n + 1) n (monoN_subset hE) $$ NG Lb with #NG1
  iclear NG Lb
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
    imod ghostMapP_insert (c + 1) (none : TicketInfo) hft $$ GMAt with ⟨GMAt, GMEt⟩
    imod ghostMapPElem_persist $$ GMEt with #GMEt
    imod ghost_map_insert (c + 1) (some κu) hfo $$ GMAo with ⟨GMAo, GMEo⟩
    imod ghost_map_elem_persist $$ GMEo with #GMEo
    imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt HU1] with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists c + 1, c, insert tickets (c + 1) (none : TicketInfo),
        insert obls (c + 1) (some κu : Option OblId)
      iframe PtrNext NG1 PtrCurr GMAt GMAo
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
    imod ghostMapP_insert (n + 1) (some (gu, ℓ, 1) : TicketInfo) hft $$ GMAt with ⟨GMAt, GMEt⟩
    icases ghostMapPElem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    imod ghost_map_insert (n + 1) (none : Option OblId) hfo $$ GMAo with ⟨GMAo, GMEo⟩
    imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt Hc GMEt GMEo Kgu] with -
    · iunfold lockInv
      iright
      iunfold lockInvAlive
      iexists n + 1, c, insert tickets (n + 1) (some (gu, ℓ, 1) : TicketInfo),
        insert obls (n + 1) (none : Option OblId)
      iframe PtrNext NG1 PtrCurr GMAt GMAo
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
      (P := lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R) (invN_subset hE) $$ INV
    imod Hacc with ⟨H, Hclose⟩
    iunfold lockInv at H
    icases H with (Hdel | H)
    · iexfalso
      iapply ownAlive_full_false $$ AL Hdel
    iunfold lockInvAlive at H
    icases H with ⟨%n', %c', %tickets', %obls', PtrNext, #NG, PtrCurr, GMAt, GMAo,
      %⟨Domt₁, Domo₁, hc0', hcn''⟩, HMt, Hc⟩
    ihave %hlt := ghostMapP_lookup $$ GMAt GMEt0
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
        ihave %h := ghostMapPElem_agree _ _ _ _ (none : TicketInfo) (some (gu, ℓ, 1)) $$
          [GMEt0]
        · iframe GMEt1 GMEt0
        simp at h
      iunfold nextOwner at Hn
      icases Hn with ⟨%g, %μ, GMEt1, HE, Gg, Kk, Of, PtrCurr0, HR⟩
      icases ghostMapPElem_combine_halves _ _ _ _ $$ [GMEt0 GMEt1] with ⟨GMEt, %h⟩
      · iframe
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₀ ∧ (1 : Measure) = μ := by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      imod ghostMapP_update (none : TicketInfo) $$ GMAt GMEt with ⟨GMAt, GMEt⟩
      imod ghostMapPElem_persist $$ GMEt with #GMEt
      imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt HE0] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n', n, insert tickets' (n + 1) (none : TicketInfo), obls'
        iframe PtrNext NG PtrCurr GMAt GMAo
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
      imod Hclose $$ [PtrNext PtrCurr GMAt GMAo HMt HE0 Hn] with -
      · iunfold lockInv
        iright
        iunfold lockInvAlive
        iexists n', c', tickets', obls'
        iframe PtrNext NG PtrCurr GMAt GMAo HMt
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
      ihave HQ := acquire_loop L i G γ dq₁ dq₂ ℓ h R E hE C Φ next curr n ((n - c').toNat) c'
        κ ℓ₀ rfl hlt' hℓ₀ $$ INV ITK CFl CFl0 Wl0 GMEo0 HW
      iunfold acqLoop at HQ
      ihave HP := (Budget.paid_gas _).1 $$ HP
      ihave HPu := (Budget.paid_gas _).1 $$ HPu
      iapply HQ $$ %gu %hgu Wgu HΦ AL CF Clk Agu GMEt0 HK HG HP HPu HT

end Acquire

/-! ## Temporal guarantees

The guarantees of `Lantana.HeapLang.Examples.TicketLockMono`, for the invariants of this file. -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [TicketLockMonoG GF]
  [FairChoices Idx]

theorem guar_lockInvAlive (γt γo γc γm : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] :
    ⊢@{IProp GF} lockInvAlive γt γo γc γm next curr R ⊨ₜ lockInvAliveTrSpec next curr := by
  unfold lockInvAlive lockInvAliveTrSpec
  iapply guar_exists
  iintro %n
  iapply guar_exists
  iintro %c
  iapply guar_exists_ghost
  iintro %tickets
  iapply guar_exists_ghost
  iintro %obls
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guar_stateFact
  iapply guar_sep (Rank.succ_le_succ_iff.mpr (Rank.zero_le r)) Rank.le_rfl
  · iapply guar_nextGe
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guar_stateFact
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply TicketLock.guar_pure_weaken (by exact fun h => ⟨h.2.2.1, h.2.2.2⟩)
  iapply TicketLock.guar_sep_drop Rank.le_rfl
  iapply TicketLock.Budgeted.guar_holderSt

theorem guar_lockInv (γt γo γc γa γm : GName) (next curr : Loc) (R : IProp GF) {r : GF.I}
    [HasRank R r] :
    ⊢@{IProp GF} lockInv γt γo γc γa γm next curr R ⊨ₜ lockInvTrSpec next curr := by
  unfold lockInv lockInvTrSpec
  iapply (guar_or (Rank.zero_le _) Rank.le_rfl :
    _ ⊢ _ -∗ lockInv γt γo γc γa γm next curr R ⊨ₜ _)
  · iapply guar_true
  · iapply guar_lockInvAlive

theorem guar_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] :
    ⊢@{IProp GF} isFairLock tl γ R ⊨ₜ fairLockTrSpec tl := by
  unfold isFairLock fairLockTrSpec
  iapply guar_exists
  iintro %next
  iapply guar_exists
  iintro %curr
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guar_pure
  iapply guar_sep Rank.le_rfl Rank.le_rfl
  · iapply guar_alwaysI_valid (Rank.lt_succ _)
      (guar_lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R)
  · iapply guar_alwaysI_valid (Rank.lt_succ _) (TicketLock.guar_lockTokenInv γ.γo γ.γk curr R)

/-- Clients see the lock's guarantee, not its invariant. -/
instance intoGuarAt_isFairLock (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    IntoGuarAt (Expr := Exp) (State := State) s (isFairLock tl γ R) (fairLockTrSpec tl) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isFairLock tl γ R⟩

theorem guar_isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] : ⊢@{IProp GF} isFairLockAlive tl γ R ⊨ₜ aliveFairLockTrSpec tl := by
  unfold isFairLockAlive aliveFairLockTrSpec
  iapply (guar_sep Rank.le_rfl Rank.le_rfl : _ ⊢ _ -∗ isFairLockAlive tl γ R ⊨ₜ _)
  · iapply guar_isFairLock
  iapply guar_exists
  iintro %next
  iapply guar_exists
  iintro %curr
  iapply guar_sep (Rank.zero_le _) Rank.le_rfl
  · iapply guar_pure
  · iapply guar_alwaysIAs_valid (Rank.lt_succ _)
      (guar_lockInvAlive γ.γt γ.γo γ.γc γ.γm next curr R)

instance intoGuarAt_isFairLockAlive (tl : Val) (γ : TicketLockName) (R : IProp GF) {r : GF.I}
    [HasRank R r] {s : GF.I} [RankLe (Rank.succ (Rank.succ r)) s] :
    IntoGuarAt (Expr := Exp) (State := State) s (isFairLockAlive tl γ R)
      (aliveFairLockTrSpec tl) :=
  .mono_rank (r := Rank.succ (Rank.succ r)) ⟨guar_isFairLockAlive tl γ R⟩

/-- A persistent alive token (as the queue keeps) rules out deletion, hence the left disjunct
of `lockInv`: the lock invariant is registered under its alive branch. -/
theorem isFairLock_register_alive (E : CoPset) (tl : Val) (γ : TicketLockName) (R : IProp GF)
    {r : GF.I} [HasRank R r] (hE : ↑invN ⊆ E) :
    isFairLock tl γ R ⊢ (γ ↪LOCK_AL{.discard}) -∗ |={E}=>m isFairLockAlive tl γ R := by
  iintro #H #AL
  unfold isFairLock
  icases H with ⟨%next, %curr, %htl, #I, #K⟩
  imod alwaysI_register (Expr := Exp) (State := State) (E := E) (N := invN)
    (P := lockInv γ.γt γ.γo γ.γc γ.γa γ.γm next curr R)
    (V := lockInvAlive γ.γt γ.γo γ.γc γ.γm next curr R) hE Rank.le_rfl $$ [] [] with #IA
  · iapply alwaysI_inv $$ I
  · imodintro
    iintro H
    iunfold lockInv at H
    icases H with (H | H)
    · iexfalso
      iapply TicketLock.ownAlive_full_false $$ AL H
    · iexact H
  imodintro
  unfold isFairLockAlive isFairLock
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

end Guarantee

end Lantana.HeapLang.Examples.TicketLockMono.Budgeted
