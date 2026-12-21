/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock.Invariant

/-! # The ticket lock: `init`, `release` and `delete`

The specifications of `init`, `release` and `delete`, each over any `NextCell` and at the
points-to, and the exchange by which the releasing thread trades the lock token for the holder's
part of `curr`. A specification hides the number of steps behind its `∃ μ`: the steps are paid by
the bill `D` of the thread with the fuel `μ` of each of its obligations. `init` makes the lock
before its protected resource is chosen: the resource is a code given to the wand of its
postcondition.

## Main statements
`init_spec_with`, `lockToken_exchange`, `release_spec_with`, `delete_spec_with` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Iris.Std.PartialMap

section Specs
variable {S : Sig} [GhostMapIn Int (Option OblId) IntMap S.Base]
  [Component (GenMap (GhostVarR Int)) S.Base]

/-- The holder of ticket `c + 1` exchanges its half of the token's ghost variable for its part
of `curr` and its half of the finally on its unlock obligation `κu`. -/
theorem lockToken_exchange {G : S.Know} {E : NSet Name} (γ : TicketLockName) (curr : Loc)
    (R : S.Code) (κu : OblId) (c : Int) (hE : ↑tokenN ⊆ E := by solve_ndisj) :
    alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) ⊢
      (γ.γk ↪VAR{.own (Qp.half 1)} c) -∗ (γ.γo ↪◯MAP[c + 1]{.discard} some κu) -∗
      |={E}=>[G] curr ↦{.own Qp.threeQuarters} vz c ∗
        finallyI 0 eventuallyN κu (Qp.half 1) (released curr c R) := by
  iintro #ITK GV #GMEo
  imod Level.alwaysI_acc (G := G) hE $$ ITK with ⟨H, Hclose⟩
  icases H with ⟨%c', (TK | ⟨%κ, GV0, PtrCurr0, #GMEo0, GEku⟩)⟩
  · iexfalso
    iapply ghostVar_full_false $$ [GV TK]
    iframe GV TK
  ihave %h := ghostVar_agree $$ [GV0 GV]
  · iframe GV0 GV
  subst h
  ihave %h := ghostMapElem_agree (v₁ := some κu) (v₂ := some κ) $$ [GMEo GMEo0]
  · iframe GMEo GMEo0
  cases h
  icases ghostVar_combine_halves $$ [GV0 GV] with ⟨GV, -⟩
  · iframe GV0 GV
  imod Hclose $$ [GV] with -
  · iexists c'
    ileft
    iexact GV
  imodintro
  iframe

variable [GhostMapIn Int TicketInfo IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
  [Component (GenMap (GhostVarR Unit)) S.Base]

/-- `init`, for a lock that keeps `next` by any `X`: the caller gets `next ↦ 0`, the alive token
and the level `ℓ` of the lock, and gives `X.own next 0` and the meaning of the protected resource
to make the lock. -/
theorem init_spec_with : ∃ μ : Measure, ∀ (ℓ : Layer) (i : ThreadId) (D : OblIds) (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (tl : Val) (γ : TicketLockName), RET tl; thCarriers i D ∗ (γ.γa ↪VAR ()) ∗
        lockLevel γ.γc (.own 1) ℓ ∗ ∃ next : Loc, next ↦ vz 0 ∗
        ∀ (X : NextCell S) (E₁ : NSet Name) (R : S.Code),
          X.own next 0 -∗ R.pred G -∗ |={E₁}=>m[G] isFairLockWith X tl γ R }} := by
  refine ⟨10, fun ℓ i D G => ?_⟩
  lwp_start
  iintro ⟨HD, HF⟩ HΦ
  ihave HF := Obl.fuels_init D 10 0 $$ HF
  unfold init
  lwp_pures
  lwp_alloc curr with Hcurr
  lwp_alloc next with Hnext
  lwp_pures
  lwp_value
  imod Obl.new_discharged ⊤ ℓ with ⟨%κu, #Dk, -⟩
  imod ghostMap_alloc (K := Int) (V := TicketInfo) (H := IntMap)
    ({[0 := none]} : IntMap TicketInfo) with ⟨%γt, Ht, Hte⟩
  ihave Hte := BigSepM.bigSepM_singleton.mp $$ Hte
  imod ghostMapElem_persist $$ Hte with #Hte
  imod ghostMap_alloc (K := Int) (V := Option OblId) (H := IntMap)
    ({[0 := some κu]} : IntMap (Option OblId)) with ⟨%γo, Ho, Hoe⟩
  ihave Hoe := BigSepM.bigSepM_singleton.mp $$ Hoe
  imod ghostMapElem_persist $$ Hoe with #Hoe
  imod ghostVar_alloc () with ⟨%γa, Ha⟩
  imod ghostVar_alloc (0 : Int) with ⟨%γk, Hk⟩
  imod lockLevel_alloc ℓ with ⟨%γc, Hc⟩
  ieval (rewrite [← Qp.quarter_add_threeQuarters]) at Hcurr
  icases Hcurr with ⟨Hcurr, Hcurr34⟩
  imodintro
  iapply HΦ $$ %(vLock next curr) %⟨γt, γo, γk, γc, γa⟩
  iframe HT HD Ha Hc
  iexists next
  iframe Hnext
  iintro %X %E₁ %R Hnext HR
  imod Level.alwaysI_alloc (G := G) (E := E₁) 1 invN (lockInv X γt γo γc γa next curr R) $$
    [Hnext Hcurr Hcurr34 Ht Ho HR] with #HI
  · iright
    iexists 0, 0, ({[0 := none]} : IntMap TicketInfo),
      ({[0 := some κu]} : IntMap (Option OblId))
    iframe Hnext Hcurr Ht Ho
    isplitr
    · ipureintro
      refine ⟨fun t => ?_, fun t => ?_, by omega, by omega⟩ <;>
        · rw [LawfulPartialMap.get?_singleton]
          grind
    isplitl []
    · iapply BigSepM.bigSepM_singleton.mpr
      iapply ticketSt_served γt γo γc κu (by omega) $$ Hte Hoe Dk
    · ileft
      iframe Hcurr34 HR
      ipureintro
      rfl
  imod Level.alwaysI_alloc (G := G) (E := E₁) 1 tokenN (lockTokenInv γo γk curr R) $$ [Hk]
    with #HK
  · iexists 0
    ileft
    iexact Hk
  imodintro
  unfold isFairLockWith
  iexists next, curr
  iframe HI HK
  ipureintro
  rfl

/-- `init`, for the lock that keeps the points-to of `next`. -/
theorem init_spec : ∃ μ : Measure, ∀ (ℓ : Layer) (i : ThreadId) (D : OblIds) (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (tl : Val) (γ : TicketLockName), RET tl; thCarriers i D ∗ (γ.γa ↪VAR ()) ∗
        lockLevel γ.γc (.own 1) ℓ ∗
        ∀ (E₁ : NSet Name) (R : S.Code), R.pred G -∗ |={E₁}=>m[G] isFairLock tl γ R }} := by
  obtain ⟨μ, h⟩ := init_spec_with (S := S)
  refine ⟨μ, fun ℓ i D G => ?_⟩
  lwp_start
  iintro Hpre HΦ
  lwp_apply h ℓ i D G $$ [$Hpre] with %tl %γ ⟨HT, HD, AL, CF, %next, Hnext, Hmk⟩
  iapply HΦ $$ %tl %γ
  iframe HT HD AL CF
  iintro %E₁ %R HR
  iapply Hmk $$ %NextCell.pointsTo %E₁ %R Hnext HR

/-- `release` serves the next ticket: the holder of the lock token on its unlock obligation `κu`,
a child of the parent `p` with no children of its own, gives back the protected resource and
discharges `κu`, which leaves the children of `p` and the bill of the thread. -/
theorem release_spec_with : ∃ μ : Measure, ∀ (X : NextCell S) (i : ThreadId) (D : OblIds)
    (p : Parent) (K : OblIds) (tl : Val) (γ : TicketLockName) (dq : DFrac) (κu : OblId)
    (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken γ κu ∗ P G ∗ (γ.γa ↪VAR{dq} ()) ∗ isFairLockWith X tl γ R }}
      hl(v(&release) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) ∗
        (γ.γa ↪VAR{dq} ()) }} := by
  refine ⟨10, fun X i D p K tl γ dq κu R P _ G => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hκu, Kku, LT, HR, AL, #IFL⟩ HΦ
  ihave HF := Obl.fuels_init D 10 0 $$ HF
  unfold lockToken isFairLockWith
  icases LT with ⟨%c, GV, #GMEtku, #GMEo⟩
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold release
  lwp_pures
  imod lockToken_exchange γ curr R κu c $$ ITK GV GMEo with ⟨PtrCurr0, GEku⟩
  lwp_load
  lwp_pures
  iinv INV with (Hdel | ⟨%n, %c', %tickets, %obls, Next, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩) Hclose
  · iexfalso
    iapply ghostVar_full_false $$ [AL Hdel]
    iframe AL Hdel
  ihave %h := pointsTo_agree $$ [PtrCurr PtrCurr0]
  · iframe PtrCurr PtrCurr0
  obtain rfl : c' = c := by simpa [vz] using h
  icombine PtrCurr PtrCurr0 as PtrCurr
  ieval (rewrite [Qp.quarter_add_threeQuarters]) at PtrCurr
  ihave %hlt := ghostMap_lookup $$ [GMAt]
  · iframe GMAt GMEtku
  have hc1 := (Domt (c' + 1)).mp (by simp [hlt])
  icases Hc with (⟨%hcn', -⟩ | ⟨%hcn', %ℓ0, %κ, #CFl, #Wl, #GMEo1, HE, -⟩)
  · iexfalso
    ipureintro
    omega
  ihave %h := ghostMapElem_agree (v₁ := some κu) (v₂ := some κ) $$ [GMEo GMEo1]
  · iframe GMEo GMEo1
  cases h
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ GEku HE
  lwp_store
  lwp_value
  ieval (rewrite [← Qp.quarter_add_threeQuarters]) at PtrCurr
  icases PtrCurr with ⟨PtrCurr, PtrCurr34⟩
  imod Level.finallyI_discharge_mupd (G := G) (E := ⊤ \ ↑invN) p K hκu $$ HK Kku HU
    [PtrCurr34 HR] with ⟨⟨PtrCurr34, HR⟩, HK, #Dku⟩
  · iframe PtrCurr34 HR
  imod Th.carriers_erase_discharged _ i D κu $$ HD Dku with HD
  by_cases hn : n = c' + 1
  · imodintro
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt PtrCurr34 HR] with -
    · iright
      iexists n, c' + 1, tickets, obls
      iframe Next GMAt GMAo PtrCurr
      isplitr
      · ipureintro
        exact ⟨Domt, Domo, by omega, by omega⟩
      isplitl [HMt]
      · iapply BigSepM.bigSepM_impl $$ HMt
        imodintro
        iintro %t %v %hv H
        have ht : t ≠ c' + 1 + 1 := by
          have := (Domt t).mp (by simp [hv])
          omega
        iapply ticketSt_release γ.γt γ.γo γ.γc κu t hc0 ht $$ GMEtku GMEo Dku H
      · ileft
        iframe PtrCurr34 HR
        ipureintro
        omega
    imodintro
    iapply HΦ
    iframe
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((Domt (c' + 1 + 1)).mpr ⟨by omega, by omega⟩)
  icases (BigSepM.bigSepM_delete hv).mp $$ HMt with ⟨Ht2, HMt⟩
  iunfold ticketSt at Ht2
  icases Ht2 with (⟨%κ', %h, -⟩ | %h | ⟨%g, %ℓ1, %μ, %h, GMEt1, GMEo2, #CFl1, Gg1, #Wg1⟩)
  · iexfalso
    ipureintro
    omega
  · iexfalso
    ipureintro
    omega
  imod Level.finallyI_alloc (G := G) (E := ⊤ \ ↑invN) (.obl g) ∅ ∅ ℓ1 μ $$ [] Gg1 [] with
    ⟨%κu1, -, Gg1, -, Kku1, OGF1, #Wlku1, ALLOC⟩
  · iapply Par.le_obl g Ordinals.Ordinal.le_rfl $$ Wg1
  · iempintro
  imod ALLOC $$ %(⊤ \ ↑invN) %0 %eventuallyN %(released curr (c' + 1) R) with HU1
  icases Level.untilI_frac_split (q₁ := Qp.half 1) (q₂ := Qp.half 1) (Qp.half_add_half 1).symm
    $$ HU1 with ⟨HU1, HU2⟩
  imod ghostMap_update (some κu1) $$ [GMAo GMEo2] with ⟨GMAo, GMEo2⟩
  · iframe GMAo GMEo2
  imod ghostMapElem_persist $$ GMEo2 with #GMEo2
  imodintro
  imod Hclose $$ [Next PtrCurr GMAt GMAo HMt PtrCurr34 HR GMEt1 HU1 HU2 Gg1 Kku1 OGF1] with -
  · iright
    iexists n, c' + 1, tickets, (insert obls (c' + 1 + 1) (some κu1))
    iframe Next GMAt GMAo PtrCurr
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
      have ht : t ≠ c' + 1 + 1 := by
        intro h
        subst h
        simp [LawfulPartialMap.get?_delete] at hv'
      iapply ticketSt_release γ.γt γ.γo γ.γc κu t hc0 ht $$ GMEtku GMEo Dku H
    · iright
      isplitr
      · ipureintro
        omega
      iexists ℓ1, κu1
      iframe CFl1 Wlku1 GMEo2 HU2
      ileft
      iexists g, μ
      iframe GMEt1 HU1 Kku1 OGF1 HR PtrCurr34
      iapply Par.kids_congr _ $$ Gg1
      intro z
      simp
  imodintro
  iapply HΦ
  iframe

/-- `release`, for the lock that keeps the points-to of `next`. -/
theorem release_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (p : Parent) (K : OblIds)
    (tl : Val) (γ : TicketLockName) (dq : DFrac) (κu : OblId) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken γ κu ∗ P G ∗ (γ.γa ↪VAR{dq} ()) ∗ isFairLock tl γ R }}
      hl(v(&release) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) ∗
        (γ.γa ↪VAR{dq} ()) }} :=
  release_spec_with.imp fun _ h => h .pointsTo

/-- `delete` serves the next ticket as `release` does, then frees both cells: the holder gives
the whole alive token for the protected resource. -/
theorem delete_spec_with : ∃ μ : Measure, ∀ (X : NextCell S) (i : ThreadId) (D : OblIds)
    (p : Parent) (K : OblIds) (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken γ κu ∗ P G ∗ (γ.γa ↪VAR ()) ∗ isFairLockWith X tl γ R }}
      hl(v(&delete) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) ∗ P G }} := by
  refine ⟨20, fun X i D p K tl γ κu R P _ G => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hκu, Kku, LT, HR, AL, #IFL⟩ HΦ
  ihave HF := Obl.fuels_init D 20 0 $$ HF
  unfold lockToken isFairLockWith
  icases LT with ⟨%c, GV, #GMEtku, #GMEo⟩
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold delete
  lwp_pures
  imod lockToken_exchange γ curr R κu c $$ ITK GV GMEo with ⟨PtrCurr0, GEku⟩
  lwp_load
  lwp_pures
  lwp_bind hl(#curr ← #((c + 1 : Int)))
  iinv INV with (Hdel | ⟨%n, %c', %tickets, %obls, Next, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩) Hclose
  · iexfalso
    iapply ghostVar_full_false $$ [AL Hdel]
    iframe AL Hdel
  ihave %h := pointsTo_agree $$ [PtrCurr PtrCurr0]
  · iframe PtrCurr PtrCurr0
  obtain rfl : c' = c := by simpa [vz] using h
  icombine PtrCurr PtrCurr0 as PtrCurr
  ieval (rewrite [Qp.quarter_add_threeQuarters]) at PtrCurr
  ihave %hlt := ghostMap_lookup $$ [GMAt]
  · iframe GMAt GMEtku
  have hc1 := (Domt (c' + 1)).mp (by simp [hlt])
  icases Hc with (⟨%hcn', -⟩ | ⟨%hcn', %ℓ0, %κ, #CFl, #Wl, #GMEo1, HE, -⟩)
  · iexfalso
    ipureintro
    omega
  ihave %h := ghostMapElem_agree (v₁ := some κu) (v₂ := some κ) $$ [GMEo GMEo1]
  · iframe GMEo GMEo1
  cases h
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ GEku HE
  lwp_store
  lwp_value
  ieval (rewrite [← Qp.quarter_add_threeQuarters]) at PtrCurr
  icases PtrCurr with ⟨PtrCurr, PtrCurr34⟩
  imod Level.finallyI_discharge_mupd (G := G) (E := ⊤ \ ↑invN) p K hκu $$ HK Kku HU
    [PtrCurr34 HR] with ⟨⟨PtrCurr34, HR⟩, HK, #Dku⟩
  · iframe PtrCurr34 HR
  imod Th.carriers_erase_discharged _ i D κu $$ HD Dku with HD
  imodintro
  imod Hclose $$ [AL] with -
  · ileft
    iexact AL
  imodintro
  icombine PtrCurr PtrCurr34 as PtrCurr
  ieval (rewrite [Qp.quarter_add_threeQuarters]) at PtrCurr
  ihave HF := Obl.fuels_erase κu D _ $$ HF
  lwp_pures
  lwp_bind hl(free(#next))
  imod X.free G next n $$ Next with ⟨PtrNext, CloseNext⟩
  lwp_free
  lwp_value
  imod CloseNext $$ PtrNext with -
  imodintro
  lwp_pures
  lwp_free
  lwp_value
  imodintro
  iapply HΦ
  iframe

/-- `delete`, for the lock that keeps the points-to of `next`. -/
theorem delete_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (p : Parent) (K : OblIds)
    (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken γ κu ∗ P G ∗ (γ.γa ↪VAR ()) ∗ isFairLock tl γ R }}
      hl(v(&delete) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) ∗ P G }} :=
  delete_spec_with.imp fun _ h => h .pointsTo

end Specs

end Lantana.HeapLang.TicketLock

end
