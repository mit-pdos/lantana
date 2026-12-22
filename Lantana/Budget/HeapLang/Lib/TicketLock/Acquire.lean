/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock.Acquire
public import Lantana.Budget.HeapLang.Lib.TicketLock.Specs

/-! # The ticket lock paid by units: `acquire`

The specification of `acquire` of `Lantana.HeapLang.TicketLock` with a unit of a depth in place
of fuel of a measure, over any `NextCell` and at the points-to. The call is paid by a unit of
`acquireDepth` for each obligation of the bill of the thread, in fuel of a layer `L` above the
lock's level `ℓ`. The unlock obligation that it returns carries a unit of a depth `d` that the
caller chooses, at `ℓ`: the thread records the measure `d.unit` with its ticket, and the lock
invariant gives the next owner the fuel that its ticket records.

The thread waits in a container at the lock's level. The loop is a clock on the tickets ahead,
whose passes are waits for the holder of the lock (`Budget.paid_wait_ind`): the wait pays the
next pass for the bill. A new container replaces the old one on each pass that does not
take the lock; its cost pays its part of the bill for the rest of that pass and for the next one.

## Main statements
`acquireDepth`, `acqLoop`, `acquire_loop`, `acquire_spec_with`, `acquire_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock.Budgeted
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Iris.Std.PartialMap

/-! ## The depth and the costs -/

/-- The depth of `acquire`, which calls nothing. -/
abbrev acquireDepth : Depth := Depth.above []

/-- The cost of one pass of the loop of `acquire`: the gas of its body. -/
abbrev passCost : Budget.Cost := .gas (Depth.inner [])

/-- The cost of a container, at the lock's level: the gas of the rest of the pass in which it is
made, and the gas of the next pass. -/
abbrev containerCost : Budget.Cost := .seq passCost passCost

/-- The cost of `acquire` for each obligation of the bill: the gas of the code before the loop,
the gas of the first pass, and a wait for each holder ahead. -/
abbrev acquireCost : Budget.Cost := .seq passCost (.seq passCost (.loop (.wait passCost)))

/-! ## `acquire` -/

section Acquire
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]

/-- What `acquire` gives the thread `i`, whose children and bill are `D`: the unlock obligation
`κu`, a new child with a unit of the depth `d` at the lock's level `ℓ`, the alive token and the
level back, the lock token, and the protected resource `HR`. -/
abbrev acqPost (i : ThreadId) (D : OblIds) (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer)
    (d : Depth) (HR : S.iProp) (κu : OblId) : S.iProp :=
  iprop(⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗ thKids i (D.insert κu) ∗ oblKids κu ∅ ∗
    Budget.unit {κu} ℓ d ∗ (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ HR)

/-- The end of `acquire`, `TicketLock.acquire_end` at the fuel `d.unit` that the thread recorded
with its ticket: the fuel of the unlock obligation is a unit of the depth `d`. -/
theorem acquire_end (i : ThreadId) (D : OblIds) (γ : TicketLockName) (dq₁ dq₂ : DFrac)
    (ℓ : Layer) (d : Depth) (curr : Loc) (R : S.Code) {P : S.Know → S.iProp} [R.Means P]
    (G : S.Know) (my : Int) (gu κu : OblId) (hgu : gu ∉ D) :
    l{{ alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) ∗
        (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) ∗
        (γ.γo ↪◯MAP[my + 1]{.discard} some κu) ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ thCarriers i (D.insert gu) ∗ thKids i (D.insert gu) ∗
        oblKids gu {κu} ∗ Obl.assigned gu 1 ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ d.unit ∗
        curr ↦{.own Qp.threeQuarters} hl_val(#my) ∗ P G ∗
        finallyI 0 eventuallyN κu (Qp.half 1) (released curr my R) }}
      hl(#()) @ G ; i ; ⊤
    l{{ (κu' : OblId), RET hl_val(#()); acqPost i D γ dq₁ dq₂ ℓ d (P G) κu' }} := by
  lwp_start
  iintro Hpre HΦ
  lwp_apply TicketLock.acquire_end i D γ dq₁ dq₂ ℓ d.unit curr R G my gu κu hgu $$ [$Hpre] with
    %κu' ⟨HT, %hκu, HD, HK, Kk, Fk, AL, CF, LT, HR⟩
  ihave Fk := (Budget.unit_singleton κu' d).2 $$ Fk
  iapply HΦ $$ %κu'
  unfold acqPost
  iframe HT HD HK Kk Fk AL CF LT HR
  ipureintro
  exact hκu

/-- The loop of `acquire` when its ticket `my + 1` is served and the thread has `curr`'s part:
one more check, which succeeds, paid by the cost of a pass for the bill `D` and for the container
`gu`. -/
theorem acquire_mine (L : Layer) (i : ThreadId) (D : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (d : Depth) (curr : Loc) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know) (my : Int) (gu κu : OblId) (hgu : gu ∉ D) :
    l{{ alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) ∗
        (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) ∗
        (γ.γo ↪◯MAP[my + 1]{.discard} some κu) ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ thCarriers i (D.insert gu) ∗ Budget.paid D L passCost ∗
        Budget.paid {gu} ℓ passCost ∗ thKids i (D.insert gu) ∗ oblKids gu {κu} ∗
        Obl.assigned gu 1 ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ d.unit ∗
        curr ↦{.own Qp.threeQuarters} hl_val(#my) ∗ P G ∗
        finallyI 0 eventuallyN κu (Qp.half 1) (released curr my R) }}
      hl(v(&(loopV curr my)) #()) @ G ; i ; ⊤
    l{{ (κu' : OblId), RET hl_val(#()); acqPost i D γ dq₁ dq₂ ℓ d (P G) κu' }} := by
  lwp_start
  iintro ⟨#ITK, #GMEt, #GMEo, AL, CF, HD, HGas, HGu, HK, Kgu, Agu, Kk, Of, PtrCurr0, HR, HE0⟩
    HΦ
  ihave HGas := (Budget.paid_gas _).1 $$ HGas
  ihave HGu := (Budget.paid_gas _).1 $$ HGu
  gas_pures
  gas_fuel HF
  lwp_load
  gas_pures
  iapply acquire_end i D γ dq₁ dq₂ ℓ d curr R G my gu κu hgu C $$
    [HT AL CF HD HK Kgu Agu Kk Of PtrCurr0 HR HE0] HΦ
  iframe ITK GMEt GMEo HT AL CF HD HK Kgu Agu Kk Of PtrCurr0 HR HE0

/-- The loop of `acquire` for the ticket `my + 1`, `ν` tickets after the holder of the lock, from
any container `gu` at the lock's level `ℓ`, which the ticket records with the fuel `d.unit`: the
clock of the tickets ahead and the cost of a pass for the bill `D` and for `gu` pay it. It is the
statement of a wait (`Budget.paid_wait_ind`), at the context `C` of the token and the
postcondition `Φ` of the caller. -/
def acqLoop (L : Layer) (i : ThreadId) (D : OblIds) (γ : TicketLockName) (dq₁ dq₂ : DFrac)
    (ℓ : Layer) (d : Depth) (HR : S.iProp) (G : S.Know) (C : List ECtxItem)
    (Φ : Val → S.iProp) (curr : Loc) (my : Int) (ν : Nat) : S.iProp :=
  iprop(∀ gu : OblId, ⌜gu ∉ D⌝ -∗ Wit.layer gu ℓ -∗ (γ.γa ↪VAR{dq₁} ()) -∗
    lockLevel γ.γc dq₂ ℓ -∗ Budget.clock D L (.wait passCost) Nat.lt_wfRel.wf ν -∗
    Obl.assigned gu 1 -∗
    (γ.γt ↪◯MAP[my + 1]{.own (Qp.half 1)} (some (gu, ℓ, d.unit) : TicketInfo)) -∗
    thCarriers i (D.insert gu) -∗ thKids i (D.insert gu) -∗ Budget.paid D L passCost -∗
    Budget.paid {gu} ℓ passCost -∗ threadExpr i C hl(v(&(loopV curr my)) #()) -∗
    (∀ κu : OblId, threadExpr i C (ofVal hl_val(#())) ∗ acqPost i D γ dq₁ dq₂ ℓ d HR κu -∗
      Φ hl_val(#())) -∗
    LWP hl(v(&(loopV curr my)) #()) @ G ; i ; ⊤ {{ Φ }})

/-- The loop of `acquire`, `ν` tickets after the holder of ticket `prev + 1`, whose unlock
obligation is `κ` at the layer `ℓ₀`: a wait for `κ`, paid for the bill `D`, runs the loop. -/
def AcqLoopSpec (X : NextCell S) (L : Layer) (i : ThreadId) (D : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (d : Depth) (R : S.Code) (P : S.Know → S.iProp) [R.Means P]
    (G : S.Know) (C : List ECtxItem) (Φ : Val → S.iProp) (next curr : Loc) (my : Int)
    (ν : Nat) : Prop :=
  ∀ (prev : Int) (κ : OblId) (ℓ₀ : Layer), ν = (my - prev).toNat → prev < my → ℓ₀ ≤ ℓ →
    ⊢ alwaysI 1 invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) -∗
      alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) -∗ lockLevelLb γ.γc ℓ -∗
      lockLevelLb γ.γc ℓ₀ -∗ Wit.layer κ ℓ₀ -∗ (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) -∗
      Budget.paid D L (.wait passCost) -∗ acqLoop L i D γ dq₁ dq₂ ℓ d (P G) G C Φ curr my ν

/-- A pass of the loop of `acquire`, in the wait for the holder's unlock obligation `κ`: the pass
receives from the wait the cost of the next pass for the bill. -/
theorem acquire_loop_inner (X : NextCell S) (L : Layer) (i : ThreadId) (D : OblIds)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (d : Depth) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know) (C : List ECtxItem) (Φ : Val → S.iProp)
    (next curr : Loc) (my : Int) (ν : Nat) (prev : Int) (κ : OblId) (ℓ₀ : Layer)
    (hν : ν = (my - prev).toNat) (hprev : prev < my)
    (IH : ∀ ν' < ν, AcqLoopSpec X L i D γ dq₁ dq₂ ℓ d R P G C Φ next curr my ν') :
    ⊢ alwaysI 1 invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) -∗
      alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) -∗ lockLevelLb γ.γc ℓ -∗
      lockLevelLb γ.γc ℓ₀ -∗ Wit.layer κ ℓ₀ -∗ (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) -∗
      (Wit.cred κ 1 ==∗ acqLoop L i D γ dq₁ dq₂ ℓ d (P G) G C Φ curr my ν) -∗
      Budget.paid D L passCost -∗ acqLoop L i D γ dq₁ dq₂ ℓ d (P G) G C Φ curr my ν := by
  unfold acqLoop
  iintro #INV #ITK #CFl #CFl0 #Wl0 #GMEo0 IHw HP %gu %hgu #Wgu AL CF Clk Agu GMEt0 HD HK HGas
    HGu HT HΦ
  ihave HGas := (Budget.paid_gas _).1 $$ HGas
  ihave HGu := (Budget.paid_gas _).1 $$ HGu
  gas_pures
  lwp_bind hl(!#curr)
  gas_fuel HF
  -- The atomic load, in the lock invariant: it observes the holder's unlock obligation.
  iinv INV with (Hdel | ⟨%n, %c, %tickets, %obls, Next, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩) Hclose
  · iexfalso
    iapply ghostVar_full_false $$ [AL Hdel]
    iframe AL Hdel
  lwp_load $$ Wl0 with Wc
  lwp_value
  icombine GMAt GMEt0 gives %hlt
  have hmy := (Domt (my + 1)).mp (by simp [hlt])
  by_cases hc : c = my
  · -- My turn.
    obtain rfl : my = c := hc.symm
    icases Hc with (⟨%h, -⟩ | ⟨%hcn', %ℓ₁, %κu, #CFl1, #Wl1, #GMEo1, HE0, (Hn | #GMEt1)⟩)
    · iexfalso
      ipureintro
      omega
    · icases Hn with ⟨%g, %μ, GMEt1, HE, Gg, Kk, Of, PtrCurr0, HR⟩
      icases ghostMapElem_combine_halves $$ [GMEt1 GMEt0] with ⟨GMEt, %h⟩
      · iframe GMEt1 GMEt0
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₁ ∧ d.unit = μ := by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      imod ghostMap_update (none : TicketInfo) $$ [GMAt GMEt] with ⟨GMAt, GMEt⟩
      · iframe GMAt GMEt
      imod ghostMapElem_persist $$ GMEt with #GMEt
      imodintro
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HE0] with -
      · iright
        iexists n, my, insert tickets (my + 1) (none : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo
        isplitr
        · ipureintro
          exact ⟨dom_insert_same Domt hmy _, Domo, hc0, hcn⟩
        isplitl [HMt]
        · iapply tickets_update _ _ _ hlt _ $$ HMt
        · iright
          isplitr
          · ipureintro
            exact hcn'
          iexists ℓ, κu
          iframe CFl1 Wl1 GMEo1 HE0
          iright
          iexact GMEt
      imodintro
      gas_pures
      iapply acquire_end i D γ dq₁ dq₂ ℓ d curr R G my gu κu hgu C $$
        [HT AL CF HD HK Gg Agu Kk Of PtrCurr0 HR HE] HΦ
      iframe ITK GMEt GMEo1 HT AL CF HD HK Gg Agu Kk Of PtrCurr0 HR HE
    · iexfalso
      icombine GMEt1 GMEt0 gives %⟨-, h⟩
      simp at h
  · -- Not my turn: a new container.
    icases (BigSepM.bigSepM_delete hlt).mp $$ HMt with ⟨Ht, HMt⟩
    iunfold ticketSt at Ht
    icases Ht with (⟨%κ', %h, #H1, -⟩ | %h | ⟨%g, %ℓ', %μ, %h, GMEt1, GMEo1, -, Kg, -⟩)
    · iexfalso
      icombine H1 GMEt0 gives %⟨-, h⟩
      simp at h
    · iexfalso
      ipureintro
      omega
    icases ghostMapElem_combine_halves $$ [GMEt1 GMEt0] with ⟨GMEt, %h'⟩
    · iframe GMEt1 GMEt0
    obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ' ∧ d.unit = μ := by
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      exact ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩
    imod Obl.discharge_leaf (⊤ \ ↑invN) (.thread i) (D.insert gu) gu (by simp) $$ HK Kg Agu
      with ⟨HK, #Dgu⟩
    imod Th.carriers_erase_discharged (⊤ \ ↑invN) i (D.insert gu) gu $$ HD Dgu with HD
    have hDgu : ∀ z, z ∈ (D.insert gu).erase gu ↔ z ∈ D := fun z => by
      rw [OblIds.mem_erase, OblIds.mem_insert]
      exact ⟨fun ⟨hz, hz'⟩ => hz'.resolve_left hz, fun hz => ⟨fun h => hgu (h ▸ hz), .inr hz⟩⟩
    ihave HK := Par.kids_congr hDgu $$ HK
    ihave HD := Th.carriers_congr hDgu $$ HD
    iclear HGu
    imod Budget.new_paid (⊤ \ ↑invN) (.thread i) D D ℓ containerCost $$ [] HK HD with
      ⟨%gu', %hgu', HK, HD, Kgu', Agu', -, Fgu', #Wgu'⟩
    · iapply Par.le_thread
    icases (Budget.paid_seq _ _).1 $$ Fgu' with ⟨HGu, HPu⟩
    ihave HGu := (Budget.paid_gas _).1 $$ HGu
    imod ghostMap_update (some (gu', ℓ, d.unit) : TicketInfo) $$ [GMAt GMEt] with ⟨GMAt, GMEt⟩
    · iframe GMAt GMEt
    icases ghostMapElem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    have hDomt' := dom_insert_same Domt hmy (some (gu', ℓ, d.unit) : TicketInfo)
    have hne : (hl_val(#c) == hl_val(#my)) = false := by simpa using hc
    icases Wc with (Wc | #Dκ)
    · -- A credit of `κ`: the next pass, by the wait.
      imodintro
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt Hc GMEt GMEo1 Kgu'] with -
      · iright
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, d.unit) : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo Hc
        isplitr
        · ipureintro
          exact ⟨hDomt', Domo, hc0, hcn⟩
        iapply BigSepM.bigSepM_insert_delete.mpr
        iframe HMt
        iapply ticketSt_queued γ.γt γ.γo γ.γc gu' ℓ d.unit h $$ GMEt GMEo1 CFl Kgu' Wgu'
      imodintro
      gas_pures
      rw [hne]
      gas_step
      imod IHw $$ Wc with HQ
      iapply HQ $$ %gu' %hgu' Wgu' AL CF Clk Agu' GMEt0 HD HK HP HPu HT HΦ
    · -- `κ` is discharged: the holder has changed, by the clock.
      icases Hc with (⟨%h2, -⟩ | ⟨%hcn', %ℓ₁, %κ₁, #CFl1, #Wl1, #GMEo1', HE1, Hn1⟩)
      · iexfalso
        ipureintro
        omega
      by_cases hpc' : prev = c
      · -- The same holder: its finally on `κ` is still in the invariant.
        iexfalso
        subst hpc'
        icombine GMEo1' GMEo0 gives %⟨-, h⟩
        cases h
        iapply Level.untilI_discharged_false $$ HE1 Dκ
      icombine GMAo GMEo0 gives %hlo
      have hp := (Domo (prev + 1)).mp (by simp [hlo])
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((Domt (prev + 1)).mpr hp)
      have hv'' : get? (Std.delete tickets (my + 1)) (prev + 1) = some v' := by
        rw [LawfulPartialMap.get?_delete]
        split
        next h => exact absurd h (by omega)
        next => exact hv'
      icases (BigSepM.bigSepM_lookup_acc hv'').mp $$ HMt with ⟨Ht, HMt⟩
      icases ticketSt_obl _ _ _ c n (prev + 1) κ $$ Ht GMEo0 with ⟨%hle, Ht⟩
      ihave HMt := HMt $$ Ht
      imodintro
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HE1 Hn1 GMEt GMEo1 Kgu'] with -
      · iright
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, d.unit) : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo
        isplitr
        · ipureintro
          exact ⟨hDomt', Domo, hc0, hcn⟩
        isplitl [HMt GMEt GMEo1 Kgu']
        · iapply BigSepM.bigSepM_insert_delete.mpr
          iframe HMt
          iapply ticketSt_queued γ.γt γ.γo γ.γc gu' ℓ d.unit h $$ GMEt GMEo1 CFl Kgu' Wgu'
        · iright
          isplitr
          · ipureintro
            exact hcn'
          iexists ℓ₁, κ₁
          iframe CFl1 Wl1 GMEo1' HE1 Hn1
      imodintro
      gas_pures
      rw [hne]
      gas_step
      have hν' : (my - c).toNat < ν := by omega
      imod Budget.clock_tick _ Nat.lt_wfRel.wf hν' $$ Clk with ⟨Clk, HW⟩
      icases lockLevel_lockLevelLb_valid $$ [CF CFl1] with ⟨CF, %hℓ₁⟩
      · iframe CF CFl1
      ihave HQ := IH _ hν' c κ₁ ℓ₁ rfl (by omega) hℓ₁ $$ INV ITK CFl CFl1 Wl1 GMEo1' HW
      iunfold acqLoop at HQ
      iapply HQ $$ %gu' %hgu' Wgu' AL CF Clk Agu' GMEt0 HD HK HP HPu HT HΦ

/-- The loop of `acquire`, by induction on the number of tickets ahead: for each holder, a wait for
its unlock obligation, which is below the layer `L` of the funds. -/
theorem acquire_loop (X : NextCell S) (L : Layer) (i : ThreadId) (D : OblIds)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (d : Depth) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know) (C : List ECtxItem) (Φ : Val → S.iProp)
    (next curr : Loc) (my : Int) (ν : Nat) :
    AcqLoopSpec X L i D γ dq₁ dq₂ ℓ d R P G C Φ next curr my ν := by
  induction ν using Nat.strongRecOn with
  | _ ν IH =>
    intro prev κ ℓ₀ hν hprev hℓ₀
    iintro #INV #ITK #CFl #CFl0 #Wl0 #GMEo0 HW
    unfold acqLoop
    iintro %gu %hgu #Wgu AL CF Clk Agu GMEt0 HD HK HGas HGu HT HΦ
    imod Budget.paid_wait_ind κ (Ordinal.lt_of_le_of_lt hℓ₀ h)
      (acqLoop L i D γ dq₁ dq₂ ℓ d (P G) G C Φ curr my ν) $$ HW Wl0 [] with HQ
    · iintro !> IHw
      imodintro
      iintro HP
      iapply acquire_loop_inner X L i D γ dq₁ dq₂ ℓ d R G C Φ next curr my ν prev κ ℓ₀ hν hprev
        IH $$ INV ITK CFl CFl0 Wl0 GMEo0 IHw HP
    iunfold acqLoop at HQ
    iapply HQ $$ %gu %hgu Wgu AL CF Clk Agu GMEt0 HD HK HGas HGu HT HΦ

/-- `acquire`, for a lock that keeps `next` by any `X`: the thread `i`, whose children and bill
are `D`, takes a ticket with `faa` and waits in a container at the lock's level `ℓ`; it gets the
unlock obligation `κu`, a new child with a unit of the depth `d` it chooses, the lock token and the
meaning of the protected resource. The call is paid by a unit of `acquireDepth` for each
obligation of `D`, in fuel of a layer `L` above `ℓ`. -/
theorem acquire_spec_with (L : Layer) (X : NextCell S) (d : Depth) (i : ThreadId) (D : OblIds)
    (tl : Val) (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L acquireDepth ∗ thKids i D ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ isFairLockWith X tl γ R }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); ⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗
        thKids i (D.insert κu) ∗ oblKids κu ∅ ∗ Budget.unit {κu} ℓ d ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ P G }} := by
  lwp_start
  iintro ⟨HD, HB, HK, AL, CF, #IFL⟩ HΦ
  imod Budget.pay acquireCost
    ⟨Depth.inner_lt_above [], Depth.inner_lt_above [], Depth.inner_lt_above []⟩ $$ HB with HP
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HGas, HP⟩
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HP, HL⟩
  ihave HGas := (Budget.paid_gas _).1 $$ HGas
  unfold isFairLockWith
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold acquire
  gas_pures
  lwp_bind hl(faa(#next, #1))
  gas_fuel HF
  -- The atomic fetch-and-add, in the lock invariant.
  iinv INV with (Hdel | ⟨%n, %c, %tickets, %obls, Next, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩) Hclose
  · iexfalso
    iapply ghostVar_full_false $$ [AL Hdel]
    iframe AL Hdel
  imod X.faa G next n $$ Next with ⟨PtrNext, CloseNext⟩
  lwp_faa
  lwp_value
  imod CloseNext $$ PtrNext with Next
  -- A new container, at the lock's layer, to receive the unlock obligation.
  imod Budget.new_paid (⊤ \ ↑invN) (.thread i) D D ℓ containerCost $$ [] HK HD with
    ⟨%gu, %hgu, HK, HD, Kgu, Agu, -, Fgu, #Wgu⟩
  · iapply Par.le_thread
  icases (Budget.paid_seq _ _).1 $$ Fgu with ⟨HGu, HPu⟩
  ihave HGu := (Budget.paid_gas _).1 $$ HGu
  icases lockLevel_get_lockLevelLb $$ CF with ⟨CF, #CFl⟩
  icases Hc with (⟨%hcn', PtrCurr0, HR⟩ | ⟨%hcn', Hc⟩)
  · -- The lock is free: the unlock obligation, in the container, and the token.
    subst hcn'
    imod Level.finallyI_alloc (G := G) (E := ⊤ \ ↑invN) (.obl gu) ∅ ∅ ℓ d.unit $$ [] Kgu [] with
      ⟨%κu, -, Kgu, -, Kk, Of, #Wlku, ALLOC⟩
    · iapply Par.le_obl gu Ordinal.le_rfl $$ Wgu
    · iempintro
    imod ALLOC $$ %(⊤ \ ↑invN) %0 %eventuallyN %(released curr c R) with HU
    icases Level.untilI_frac_split (q₁ := Qp.half 1) (q₂ := Qp.half 1) (Qp.half_add_half 1).symm
      $$ HU with ⟨HU1, HU2⟩
    obtain ⟨hft, Domt'⟩ := dom_insert_succ Domt hc0 (none : TicketInfo)
    obtain ⟨hfo, Domo'⟩ := dom_insert_succ Domo hc0 (some κu : Option OblId)
    imod ghostMap_insert_persist (c + 1) (none : TicketInfo) hft $$ GMAt with ⟨GMAt, #GMEt⟩
    imod ghostMap_insert_persist (c + 1) (some κu) hfo $$ GMAo with ⟨GMAo, #GMEo⟩
    imodintro
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HU1] with -
    · iright
      iexists c + 1, c, insert tickets (c + 1) (none : TicketInfo),
        insert obls (c + 1) (some κu : Option OblId)
      iframe Next PtrCurr GMAt GMAo
      isplitr
      · ipureintro
        exact ⟨Domt', Domo', hc0, by omega⟩
      isplitl [HMt]
      · iapply tickets_insert γ.γt γ.γo γ.γc tickets _ hft $$ HMt
        iapply ticketSt_next
      · iright
        isplitr
        · ipureintro
          omega
        iexists ℓ, κu
        iframe CFl Wlku GMEo HU1
        iright
        iexact GMEt
    imodintro
    gas_step
    gas_step
    gas_step
    iapply acquire_mine L i D γ dq₁ dq₂ ℓ d curr R G c gu κu hgu C $$
      [HT AL CF HD HP HPu HK Kgu Agu Kk Of PtrCurr0 HR HU2] HΦ
    iframe ITK GMEt GMEo HT AL CF HD HP HPu HK Agu Kk Of PtrCurr0 HR HU2
    iapply Par.kids_congr _ $$ Kgu
    intro z
    simp
  · -- The lock is taken: wait in the container.
    obtain ⟨hft, Domt'⟩ := dom_insert_succ Domt (by omega) (some (gu, ℓ, d.unit) : TicketInfo)
    obtain ⟨hfo, Domo'⟩ := dom_insert_succ Domo (by omega) (none : Option OblId)
    imod ghostMap_insert (n + 1) (some (gu, ℓ, d.unit) : TicketInfo) hft $$ GMAt with
      ⟨GMAt, GMEt⟩
    icases ghostMapElem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    imod ghostMap_insert (n + 1) (none : Option OblId) hfo $$ GMAo with ⟨GMAo, GMEo⟩
    imodintro
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt Hc GMEt GMEo Kgu] with -
    · iright
      iexists n + 1, c, insert tickets (n + 1) (some (gu, ℓ, d.unit) : TicketInfo),
        insert obls (n + 1) (none : Option OblId)
      iframe Next PtrCurr GMAt GMAo
      isplitr
      · ipureintro
        exact ⟨Domt', Domo', hc0, by omega⟩
      isplitl [HMt GMEt GMEo Kgu]
      · iapply tickets_insert γ.γt γ.γo γ.γc tickets _ hft $$ HMt
        iapply ticketSt_queued γ.γt γ.γo γ.γc gu ℓ d.unit (by omega) $$ GMEt GMEo CFl Kgu Wgu
      · iapply holderSt_mono_n γ.γt γ.γo γ.γc curr R G hcn'
        iright
        isplitr
        · ipureintro
          exact hcn'
        iexact Hc
    imodintro
    gas_step
    gas_step
    gas_step
    -- My turn, or wait: the first check, in the lock invariant.
    iapply Sig.fupd_glwp
    iinv INV with (Hdel | ⟨%n', %c', %tickets', %obls', Next, PtrCurr, GMAt, GMAo,
      %⟨Domt₁, Domo₁, hc0', hcn''⟩, HMt, Hc⟩) Hclose
    · iexfalso
      iapply ghostVar_full_false $$ [AL Hdel]
      iframe AL Hdel
    icombine GMAt GMEt0 gives %hlt
    have hmy := (Domt₁ (n + 1)).mp (by simp [hlt])
    icases (BigSepM.bigSepM_lookup_acc hlt).mp $$ HMt with ⟨Ht, HMt⟩
    icases ticketSt_waiting _ _ _ c' n' (n + 1) _ $$ Ht GMEt0 with ⟨%hle, Ht, GMEt0⟩
    ihave HMt := HMt $$ Ht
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
        icombine GMEt1 GMEt0 gives %⟨-, h⟩
        simp at h
      icases Hn with ⟨%g, %μ, GMEt1, HE, Gg, Kk, Of, PtrCurr0, HR⟩
      icases ghostMapElem_combine_halves $$ [GMEt1 GMEt0] with ⟨GMEt, %h⟩
      · iframe GMEt1 GMEt0
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₀ ∧ d.unit = μ := by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      imod ghostMap_update (none : TicketInfo) $$ [GMAt GMEt] with ⟨GMAt, GMEt⟩
      · iframe GMAt GMEt
      imod ghostMapElem_persist $$ GMEt with #GMEt
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HE0] with -
      · iright
        iexists n', n, insert tickets' (n + 1) (none : TicketInfo), obls'
        iframe Next PtrCurr GMAt GMAo
        isplitr
        · ipureintro
          exact ⟨dom_insert_same Domt₁ ⟨by omega, hmy.2⟩ _, Domo₁, hc0', hcn''⟩
        isplitl [HMt]
        · iapply tickets_update _ _ _ hlt _ $$ HMt
        · iright
          isplitr
          · ipureintro
            exact hcn2
          iexists ℓ, κ
          iframe CFl0 Wl0 GMEo0 HE0
          iright
          iexact GMEt
      imodintro
      iapply acquire_mine L i D γ dq₁ dq₂ ℓ d curr R G n gu κ hgu C $$
        [HT AL CF HD HP HPu HK Gg Agu Kk Of PtrCurr0 HR HE] HΦ
      iframe ITK GMEt GMEo0 HT AL CF HD HP HPu HK Gg Agu Kk Of PtrCurr0 HR HE
    · -- Not my turn: the loop.
      have hlt' : c' < n := by omega
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt HE0 Hn] with -
      · iright
        iexists n', c', tickets', obls'
        iframe Next PtrCurr GMAt GMAo HMt
        isplitr
        · ipureintro
          exact ⟨Domt₁, Domo₁, hc0', hcn''⟩
        iright
        isplitr
        · ipureintro
          exact hcn2
        iexists ℓ₀, κ
        iframe CFl0 Wl0 GMEo0 HE0 Hn
      imodintro
      icases lockLevel_lockLevelLb_valid $$ [CF CFl0] with ⟨CF, %hℓ₀⟩
      · iframe CF CFl0
      imod Budget.paid_loop _ Nat.lt_wfRel.wf (n - c').toNat $$ HL with ⟨Clk, HW⟩
      ihave HQ := acquire_loop X L i D γ dq₁ dq₂ ℓ h d R G C Φ next curr n ((n - c').toNat) c' κ
        ℓ₀ rfl hlt' hℓ₀ $$ INV ITK CFl CFl0 Wl0 GMEo0 HW
      iunfold acqLoop at HQ
      iapply HQ $$ %gu %hgu Wgu AL CF Clk Agu GMEt0 HD HK HP HPu HT HΦ

/-- `acquire`, for the lock that keeps the points-to of `next`. -/
theorem acquire_spec (L : Layer) (d : Depth) (i : ThreadId) (D : OblIds) (tl : Val)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (h : ℓ < L) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L acquireDepth ∗ thKids i D ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ isFairLock tl γ R }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); ⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗
        thKids i (D.insert κu) ∗ oblKids κu ∅ ∗ Budget.unit {κu} ℓ d ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ P G }} :=
  acquire_spec_with L .pointsTo d i D tl γ dq₁ dq₂ ℓ h R G

end Acquire

end Lantana.HeapLang.TicketLock.Budgeted

end
