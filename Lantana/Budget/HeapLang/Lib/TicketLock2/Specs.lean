/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock2.Specs
public import Lantana.Budget.HeapLang.Tactics

/-! # The starvation-free ticket lock paid by units: `init` and `release`

The specifications of `init` and `release` of `Lantana.HeapLang.TicketLock2` with a unit of a
depth in place of fuel of a measure. Each function calls nothing and has a depth of its own
(`initDepth`, `releaseDepth`); a call is paid by one unit of it for each obligation of the bill of
the thread, `Budget.unit D L d`, in fuel of any layer `L`. The program, the invariant, the handles
and the token are the lock's.

## Main statements
`initDepth`, `releaseDepth`, `init_spec`, `release_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock2.Budgeted
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (IntMap vLock)
open Ordinals (Ordinal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure Iris.Std.PartialMap

/-! ## The depths -/

/-- The depth of `init`, which calls nothing. -/
abbrev initDepth : Depth := Depth.above []

/-- The depth of `release`, which calls nothing. -/
abbrev releaseDepth : Depth := Depth.above []

/-! ## The specifications -/

section Specs
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- `init`: the caller gets the level `ℓ` of the lock, and gives the meaning of the protected
resource to make the lock. The ticket `0` is served, with a discharged obligation. The call is
paid by a unit of `initDepth` for each obligation of the bill `D` of the thread. -/
theorem init_spec (L ℓ : Layer) (i : ThreadId) (D : OblIds) (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L initDepth }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (tl : Val) (γ : TicketLockName), RET tl; thCarriers i D ∗ lockLevel γ.γc (.own 1) ℓ ∗
        ∀ (E₁ : NSet Name) (R : S.Code), R.pred G -∗ |={E₁}=>m[G] isFairLock tl γ R }} := by
  lwp_start
  iintro ⟨HD, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_pures
  gas_fuel HF
  lwp_alloc curr with Hcurr
  gas_fuel HF
  lwp_alloc next with Hnext
  gas_pures
  lwp_value
  imod Obl.new_discharged ⊤ (tkLayer ℓ 0) with ⟨%κ, #Dk, #Wk⟩
  imod ghostMap_alloc (K := Int) (V := OblId) (H := IntMap) ({[0 := κ]} : IntMap OblId) with
    ⟨%γt, Ht, Hte⟩
  ihave Hte := BigSepM.bigSepM_singleton.mp $$ Hte
  imod ghostMapElem_persist $$ Hte with #Hte
  imod ghostMap_alloc (K := Int) (V := Bool) (H := IntMap) ({[0 := true]} : IntMap Bool) with
    ⟨%γa, Ha, Hae⟩
  ihave Hae := BigSepM.bigSepM_singleton.mp $$ Hae
  imod ghostMapElem_persist $$ Hae with #Hae
  imod lockLevel_alloc ℓ with ⟨%γc, Hc⟩
  ihave #Hcl := lockLevelLb_of_lockLevel $$ Hc
  icases Hcurr with ⟨Hcurr, Hcurr'⟩
  imodintro
  iapply HΦ $$ %(vLock next curr) %⟨γt, γa, γc⟩
  iframe HT HD Hc
  iintro %E₁ %R HR
  imod Level.alwaysI_alloc (G := G) (E := E₁) 1 invN (lockInv γt γa γc next curr R) $$
    [Hnext Hcurr Hcurr' Ht Ha HR] with #HI
  · iexists 0, 0, ({[0 := κ]} : IntMap OblId), ({[0 := true]} : IntMap Bool)
    iframe Hnext Hcurr Ht Ha
    isplitr
    · ipureintro
      refine ⟨fun t => ?_, fun t => ?_, by omega, by omega⟩ <;>
        · rw [LawfulPartialMap.get?_singleton]
          grind
    isplitl []
    · iapply BigSepM.bigSepM_singleton.mpr
      iapply (ticketEntry_iff γt γc curr R 0 0 0 κ).mpr
      isplitl []
      · iexists ℓ
        iframe Hte Wk Hcl
      · ileft
        iframe Dk
        ipureintro
        omega
    isplitl []
    · iapply BigSepM.bigSepM_singleton.mpr
      iapply (ackEntry_iff γa 0 0 0).mpr
      ileft
      iframe Hae
      ipureintro
      omega
    · ileft
      iframe Hcurr' HR
      ipureintro
      rfl
  imodintro
  unfold isFairLock
  iexists next, curr
  iframe HI
  ipureintro
  rfl

/-- `release` serves the next ticket: the holder of the lock token on its unlock obligation `κu`,
a child of the parent `p` with no children of its own, gives back the protected resource and
discharges `κu`, which leaves the children of `p` and the bill of the thread. The call is paid by
a unit of `releaseDepth` for each obligation of the bill `D` of the thread. -/
theorem release_spec (L : Layer) (i : ThreadId) (D : OblIds) (p : Parent) (K : OblIds)
    (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L releaseDepth ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken tl γ κu R ∗ P G ∗ isFairLock tl γ R }}
      hl(v(&release) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hκu, Kku, LT, HR, #IFL⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold lockToken isFairLock
  icases LT with ⟨%next, %curr, %u, %htl, PtrCu, #GMEtu, HEu⟩
  icases IFL with ⟨%next', %curr', %htl', #INV⟩
  subst htl
  obtain ⟨rfl, rfl⟩ : next = next' ∧ curr = curr' := by simpa using htl'
  unfold release
  gas_pures
  gas_fuel HF
  lwp_load
  gas_pures
  gas_fuel HF
  iinv INV with ⟨%n, %c, %tickets, %acks, Next, PtrCurr, GMAt, GMAa,
    %⟨Domt, Doma, hc0, hcn⟩, HMt, HMa, Hlast⟩ Hclose
  ihave %h := pointsTo_agree $$ [PtrCurr PtrCu]
  · iframe PtrCurr PtrCu
  obtain rfl : c = u := by simpa using h
  icombine PtrCurr PtrCu as PtrCurr
  lwp_store
  lwp_value
  icases PtrCurr with ⟨PtrCurr, PtrCu⟩
  -- The ticket `c + 1` is the holder's: its obligation `κu` is pending.
  ihave %hlt := ghostMap_lookup $$ [GMAt]
  · iframe GMAt GMEtu
  icases (BigSepM.bigSepM_delete hlt).mp $$ HMt with ⟨Hu, HMt⟩
  icases (ticketEntry_iff _ _ _ _ _ _ _ _).mp $$ Hu with ⟨Hu1, (⟨%hu, -⟩ | ⟨%hu, HEu'⟩)⟩
  · iexfalso
    ipureintro
    omega
  -- The lock is taken: the acknowledgement of `c + 1` is there.
  icases Hlast with (⟨%hcn', -⟩ | ⟨%hcn', (⟨-, PtrCurr', -⟩ | #Ha)⟩)
  · iexfalso
    ipureintro
    omega
  · iexfalso
    ihave %h := pointsTo_agree $$ [PtrCurr PtrCurr']
    · iframe PtrCurr PtrCurr'
    ipureintro
    simp at h
    omega
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HEu HEu'
  imod Level.finallyI_discharge_mupd (G := G) (E := ⊤ \ ↑invN) p K hκu $$ HK Kku HU
    [PtrCu HR] with ⟨⟨PtrCu, HR⟩, HK, #Dku⟩
  · iframe PtrCu HR
  imod Th.carriers_erase_discharged _ i D κu $$ HD Dku with HD
  have hdel : ∀ {t : Int} {κ : OblId}, get? (delete tickets (c + 1)) t = some κ → t ≠ c + 1 := by
    intro t κ h ht
    subst ht
    simp [LawfulPartialMap.get?_delete] at h
  imodintro
  imod Hclose $$ [Next PtrCurr GMAt GMAa HMt HMa Hu1 PtrCu HR] with -
  · iexists n, c + 1, tickets, acks
    iframe Next PtrCurr GMAt GMAa
    isplitr
    · ipureintro
      exact ⟨Domt, Doma, by omega, by omega⟩
    isplitl [HMt Hu1]
    · iapply (BigSepM.bigSepM_delete hlt).mpr
      isplitl [Hu1]
      · iapply (ticketEntry_iff _ _ _ _ _ _ _ _).mpr
        iframe Hu1
        ileft
        iframe Dku
        ipureintro
        omega
      · iapply BigSepM.bigSepM_impl $$ HMt
        imodintro
        iintro %t %κ %hκ H
        iapply ticketEntry_serve _ _ _ _ _ (hdel hκ) $$ H
    by_cases hn : c + 1 = n
    · -- No ticket is pending: the lock is free.
      isplitl [HMa]
      · iapply BigSepM.bigSepM_impl $$ HMa
        imodintro
        iintro %t %a %hta H
        have := (Doma t).mp (by simp [hta])
        iapply ackEntry_serve _ hc0 (by omega) $$ Ha H
      ileft
      iframe PtrCu HR
      ipureintro
      exact hn
    -- The next ticket `c + 2` is pending: the lock is free for it.
    obtain ⟨a, hta⟩ := Option.isSome_iff_exists.mp ((Doma (c + 1 + 1)).mpr ⟨by omega, by omega⟩)
    icases (BigSepM.bigSepM_delete hta).mp $$ HMa with ⟨Ha2, HMa⟩
    icases (ackEntry_iff _ _ _ _).mp $$ Ha2 with (⟨%ha, -⟩ | %ha | ⟨%ha, Ma2⟩)
    · iexfalso
      ipureintro
      omega
    · iexfalso
      ipureintro
      omega
    isplitl [HMa]
    · iapply (BigSepM.bigSepM_delete hta).mpr
      isplitr
      · iapply (ackEntry_iff _ _ _ _).mpr
        iright
        ileft
        ipureintro
        rfl
      · iapply BigSepM.bigSepM_impl $$ HMa
        imodintro
        iintro %t %a' %hta' H
        have hne : t ≠ c + 1 + 1 := by
          intro ht
          subst ht
          simp [LawfulPartialMap.get?_delete] at hta'
        iapply ackEntry_serve _ hc0 hne $$ Ha H
    iright
    isplitr
    · ipureintro
      omega
    ileft
    iframe Ma2 PtrCu HR
  imodintro
  iapply HΦ
  iframe

end Specs

end Lantana.HeapLang.TicketLock2.Budgeted

end
