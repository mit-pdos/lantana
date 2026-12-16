/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock.Invariant

/-! # The ticket lock: `init`, `release` and `delete`

The specifications `init_spec` (measure `10`), `release_spec` (`10`) and `delete_spec` (`20`),
each the instance at `NextCell.pointsTo` of a specification over any `NextCell`
(`init_spec_with`, `release_spec_with`, `delete_spec_with`), and `lockToken_exchange`, by which
the releasing thread trades the lock token for the holder's part of `curr`.

See `Lantana/HeapLang/Examples/TicketLock/Acquire.lean` for `acquire`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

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
  lwp_pures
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
  lwp_pures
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
      iapply ticketSt_served γt γo γc κu (by omega) $$ Hte Hoe Dk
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
    alwaysI tokenN (lockTokenInv γ.γo γ.γk curr R) ⊢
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
    iapply ghost_var_full_false $$ GV TK
  ihave %h := ghost_var_agree _ _ _ _ _ $$ GV0 GV
  subst h
  ihave %h := ghost_map_elem_agree _ _ _ _ (some κu) (some κ) $$ [GMEo GMEo0]
  · iframe GMEo GMEo0
  cases h
  icases ghost_var_combine_halves _ _ _ $$ [GV0 GV] with ⟨GV, -⟩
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
  lwp_pures
  -- Exchange the token.
  imod lockToken_exchange E hE γ curr R κu c $$ ITK GV GMEo with ⟨PtrCurr0, GEku⟩
  lwp_bind hl(!#curr) HT
  icases Obl.fuels_add 1 5 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_pures
  -- The store, in the lock invariant.
  ihave Hacc := alwaysI_acc (E := E) (N := invN)
    (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) (invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd _ _ _ $$ Hacc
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
  ihave HU := finallyI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ GEku HE
  ihave HU := finallyI_discharge_obl (E := E \ ↑invN) (eventuallyN_subset hE) $$ HU
  ihave HU := fupd_mupd _ _ _ $$ HU
  imod HU with Hdis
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
        · iapply ticketSt_next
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
  lwp_pures
  -- Exchange the token.
  imod lockToken_exchange E hE γ curr R κu c $$ ITK GV GMEo with ⟨PtrCurr0, GEku⟩
  lwp_bind hl(!#curr) HT
  icases Obl.fuels_add 1 12 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_pures
  -- The store, in the lock invariant.
  lwp_bind hl(#curr ← #((c + 1 : Int))) HT
  ihave Hacc := alwaysI_acc (E := E) (N := invN)
    (P := lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) (invN_subset hE) $$ INV
  ihave Hacc := fupd_mupd _ _ _ $$ Hacc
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
  ihave HU := finallyI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ GEku HE
  ihave HU := finallyI_discharge_obl (E := E \ ↑invN) (eventuallyN_subset hE) $$ HU
  ihave HU := fupd_mupd _ _ _ $$ HU
  imod HU with Hdis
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
  lwp_pures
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
  lwp_pures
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

end Lantana.HeapLang.Examples.TicketLock
