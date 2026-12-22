/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock.Specs

/-! # The ticket lock: `acquire`

The specification of `acquire`, over any `NextCell` and at the points-to. The thread takes a
ticket with `faa` and waits in a container, a new child at the lock's level recorded with its
ticket; when the ticket is served the unlock obligation moves up from the container to the
thread. The waiting loop is proved by two inductions: on the number of tickets ahead, paid by
`embedFuels`, and, while one holder keeps the lock, on the witness of its unlock obligation, paid
by `Wit.fuels`.

## Main statements
`acquire_loop`, `acquire_spec_with`, `acquire_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Iris.Std.PartialMap

/-! ## The fuels of the loop -/

/-- The fuels the loop spends per holder of the lock ahead of the thread: `50 + 50 * ▽` at the
layer above the lock's `ℓ`, for each obligation of the bill `D`. -/
abbrev embedMap (D : OblIds) (ℓ : Layer) : OblMap (Layer × Measure) :=
  ∅ ∪ (FiniteMap.ofSet (ℓ.succ, (50 + 50 * ▽ : Measure)) D : OblMap (Layer × Measure))

/-- The fuels the loop spends per credit of the holder's unlock obligation: `50` at the layer
above the lock's `ℓ`, for each obligation of the bill `D`. -/
abbrev witMap (D : OblIds) (ℓ : Layer) : OblMap (Layer × Measure) :=
  ∅ ∪ (FiniteMap.ofSet (ℓ.succ, (50 : Measure)) D : OblMap (Layer × Measure))

theorem bigSepM_embedMap {S : Sig} (D : OblIds) (ℓ : Layer) :
    ([∗map] f ↦ lm ∈ embedMap D ℓ, (Obl.fuel f lm.1 lm.2 : S.iProp)) ⊣⊢
      [∗set] g ∈ D, Obl.fuel g ℓ.succ (50 + 50 * ▽) := by
  rw [embedMap, OblMap.empty_union]
  exact BigSepM.bigSepM_ofSet _ D _

theorem bigSepM_witMap {S : Sig} (D : OblIds) (ℓ : Layer) :
    ([∗map] f ↦ lm ∈ witMap D ℓ, (Obl.fuel f lm.1 lm.2 : S.iProp)) ⊣⊢
      [∗set] g ∈ D, Obl.fuel g ℓ.succ 50 := by
  rw [witMap, OblMap.empty_union]
  exact BigSepM.bigSepM_ofSet _ D _

/-! ## `acquire` -/

section Acquire
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]

/-- The loop of `acquire`, waiting on `curr` for the ticket `my`. -/
abbrev loopV (curr : Loc) (my : Int) : Val :=
  hl_val(rec loop _ := if !#curr = #my then #() else loop #())

/-- What `acquire` gives the thread `i`, whose children and bill are `D`: the unlock obligation
`κu`, a new child with the fuel `m` at the lock's level `ℓ`, the alive token and the level back,
the lock token, and the protected resource `HR`. -/
abbrev acqPost (i : ThreadId) (D : OblIds) (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer)
    (m : Measure) (HR : S.iProp) (κu : OblId) : S.iProp :=
  iprop(⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗ thKids i (D.insert κu) ∗ oblKids κu ∅ ∗
    Obl.fuel κu ℓ m ∗ (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ HR)

/-- The end of `acquire`, once `curr` holds `my`: the unlock obligation `κu` moves up from the
container `gu` to the thread, `gu` is discharged, and the lock token is taken from its
invariant. -/
theorem acquire_end (i : ThreadId) (D : OblIds) (γ : TicketLockName) (dq₁ dq₂ : DFrac)
    (ℓ : Layer) (m : Measure) (curr : Loc) (R : S.Code) {P : S.Know → S.iProp} [R.Means P]
    (G : S.Know) (my : Int) (gu κu : OblId) (hgu : gu ∉ D) :
    l{{ alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) ∗
        (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) ∗
        (γ.γo ↪◯MAP[my + 1]{.discard} some κu) ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ thCarriers i (D.insert gu) ∗ thKids i (D.insert gu) ∗
        oblKids gu {κu} ∗ Obl.assigned gu 1 ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗
        curr ↦{.own Qp.threeQuarters} hl_val(#my) ∗ P G ∗
        finallyI 0 eventuallyN κu (Qp.half 1) (released curr my R) }}
      hl(#()) @ G ; i ; ⊤
    l{{ (κu' : OblId), RET hl_val(#()); acqPost i D γ dq₁ dq₂ ℓ m (P G) κu' }} := by
  lwp_start
  iintro ⟨#ITK, #GMEt, #GMEo, AL, CF, HD, HK, Kgu, Agu, Kk, Of, PtrCurr0, HR, HE0⟩ HΦ
  imod Obl.move_up ⊤ (.thread i) (D.insert gu) (D.insert gu) gu {κu} κu (by simp) (by simp) $$
    HK HD Kgu with ⟨%hκu, HK, HD, Kgu⟩
  imod Obl.discharge_leaf ⊤ (.thread i) _ gu (by simp) $$ HK [Kgu] Agu with ⟨HK, #Dgu⟩
  · iapply Par.kids_congr _ $$ Kgu
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ gu $$ HD Dgu with HD
  have hDκu : ∀ z, z ∈ ((D.insert gu).insert κu).erase gu ↔ z ∈ D.insert κu := by
    intro z
    simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert] at hκu ⊢
    grind
  ihave HK := Par.kids_congr hDκu $$ HK
  ihave HD := Th.carriers_congr hDκu $$ HD
  iinv ITK with ⟨%c', (GV | ⟨%κ', -, PtrCurr1, -⟩)⟩ Hclose
  rotate_left
  · iexfalso
    ihave %⟨h, -⟩ := pointsTo_valid_2 $$ [PtrCurr0 PtrCurr1]
    · iframe PtrCurr0 PtrCurr1
    exact absurd h (by simp [Valid.Valid, Op.op, DFrac.op, DFrac.valid]; grind)
  imod ghostVar_update my $$ GV with GV
  icases ghostVar_halves $$ GV with ⟨GV, GV0⟩
  lwp_value
  imodintro
  imod Hclose $$ [GV0 PtrCurr0 HE0] with -
  · iexists my
    iright
    iexists κu
    iframe GV0 PtrCurr0 HE0 GMEo
  imodintro
  iapply HΦ $$ %κu
  unfold acqPost lockToken
  iframe HT HK HD Kk Of AL CF HR
  isplitr
  · ipureintro
    simp only [Std.ExtTreeSet.mem_insert] at hκu
    grind
  iexists my
  iframe GV GMEt GMEo

/-- The loop of `acquire` when its ticket `my + 1` is served and the thread has `curr`'s part:
one more check, which succeeds. -/
theorem acquire_mine (i : ThreadId) (D : OblIds) (γ : TicketLockName) (dq₁ dq₂ : DFrac)
    (ℓ : Layer) (m : Measure) (curr : Loc) (R : S.Code) {P : S.Know → S.iProp} [R.Means P]
    (G : S.Know) (my : Int) (gu κu : OblId) (hgu : gu ∉ D) :
    l{{ alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) ∗
        (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) ∗
        (γ.γo ↪◯MAP[my + 1]{.discard} some κu) ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ thCarriers i (D.insert gu) ∗ Obl.fuels (D.insert gu) 4 ∗
        thKids i (D.insert gu) ∗ oblKids gu {κu} ∗ Obl.assigned gu 1 ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ m ∗ curr ↦{.own Qp.threeQuarters} hl_val(#my) ∗ P G ∗
        finallyI 0 eventuallyN κu (Qp.half 1) (released curr my R) }}
      hl(v(&(loopV curr my)) #()) @ G ; i ; ⊤
    l{{ (κu' : OblId), RET hl_val(#()); acqPost i D γ dq₁ dq₂ ℓ m (P G) κu' }} := by
  lwp_start
  iintro ⟨#ITK, #GMEt, #GMEo, AL, CF, HD, HF, HK, Kgu, Agu, Kk, Of, PtrCurr0, HR, HE0⟩ HΦ
  lwp_pures
  lwp_load
  lwp_pures
  rw [beq_self_eq_true]
  lwp_pures
  iapply acquire_end i D γ dq₁ dq₂ ℓ m curr R G my gu κu hgu C $$
    [HT AL CF HD HK Kgu Agu Kk Of PtrCurr0 HR HE0] HΦ
  iframe ITK GMEt GMEo HT AL CF HD HK Kgu Agu Kk Of PtrCurr0 HR HE0

/-- The loop of `acquire` for the ticket `my + 1`, `ν` tickets after the holder of ticket
`prev + 1`, whose unlock obligation is `κ` at layer `ℓ₀`. The thread waits in the container `gu`
at the lock's layer `ℓ`; the outer induction is on `ν` (`embedFuels`), the inner one on `κ`'s
witness (`Wit.fuels`), started with the fuel `50 * ▽` of the bill `D`. -/
def AcqLoopSpec (X : NextCell S) (i : ThreadId) (D : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (m : Measure) (R : S.Code) (P : S.Know → S.iProp)
    [R.Means P] (G : S.Know) (next curr : Loc) (my : Int) (ν : Nat) : Prop :=
  ∀ (prev : Int) (κ : OblId) (ℓ₀ : Layer) (gu : OblId), ν = (my - prev).toNat → prev < my →
    ℓ₀ ≤ ℓ → gu ∉ D →
    l{{ alwaysI 1 invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) ∗
        alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) ∗ lockLevelLb γ.γc ℓ ∗
        lockLevelLb γ.γc ℓ₀ ∗ Wit.layer κ ℓ₀ ∗ (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) ∗
        Wit.layer gu ℓ ∗ (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗
        embedFuels Nat.lt_wfRel.wf ν (embedMap D ℓ) ∗
        ([∗set] g ∈ D, Obl.fuel g ℓ.succ (50 * ▽)) ∗ Obl.assigned gu 1 ∗
        (γ.γt ↪◯MAP[my + 1]{.own (Qp.half 1)} (some (gu, ℓ, m) : TicketInfo)) ∗
        thCarriers i (D.insert gu) ∗ Obl.fuels (D.insert gu) 4 ∗ thKids i (D.insert gu) }}
      hl(v(&(loopV curr my)) #()) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); acqPost i D γ dq₁ dq₂ ℓ m (P G) κu }}

/-- An iteration of the loop of `acquire`, by witness induction on the holder's unlock
obligation `κ`. -/
theorem acquire_loop_inner (X : NextCell S) (i : ThreadId) (D : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (m : Measure) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know) (next curr : Loc) (my : Int) (ν : Nat) (prev : Int) (κ : OblId)
    (ℓ₀ : Layer) (hν : ν = (my - prev).toNat) (hprev : prev < my)
    (IH : ∀ ν' < ν, AcqLoopSpec X i D γ dq₁ dq₂ ℓ m R P G next curr my ν') :
    ∀ (α : Fuel) (gu : OblId), gu ∉ D →
    l{{ alwaysI 1 invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) ∗
        alwaysI 1 tokenN (lockTokenInv γ.γo γ.γk curr R) ∗ lockLevelLb γ.γc ℓ ∗
        lockLevelLb γ.γc ℓ₀ ∗ Wit.layer κ ℓ₀ ∗ (γ.γo ↪◯MAP[prev + 1]{.discard} some κ) ∗
        Wit.layer gu ℓ ∗ (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗
        embedFuels Nat.lt_wfRel.wf ν (embedMap D ℓ) ∗ Wit.fuels κ ℓ₀ α (witMap D ℓ) ∗
        Obl.assigned gu 1 ∗
        (γ.γt ↪◯MAP[my + 1]{.own (Qp.half 1)} (some (gu, ℓ, m) : TicketInfo)) ∗
        thCarriers i (D.insert gu) ∗ Obl.fuels (D.insert gu) 4 ∗ thKids i (D.insert gu) }}
      hl(v(&(loopV curr my)) #()) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); acqPost i D γ dq₁ dq₂ ℓ m (P G) κu }} := by
  intro α
  induction α using WellFounded.induction Ordinal.lt_wf with
  | h α IHα =>
  intro gu hgu
  lwp_start
  iintro ⟨#INV, #ITK, #CFl, #CFl0, #Wl0, #GMEo0, #Wgu, AL, CF, EFs, WFs, Agu, GMEt0, HD, HF, HK⟩
    HΦ
  lwp_pures
  lwp_bind hl(!#curr)
  -- The atomic load, in the lock invariant: it observes the holder's unlock obligation.
  iinv INV with (Hdel | ⟨%n, %c, %tickets, %obls, Next, PtrCurr, GMAt, GMAo,
    %⟨Domt, Domo, hc0, hcn⟩, HMt, Hc⟩) Hclose
  · iexfalso
    iapply ghostVar_full_false $$ [AL Hdel]
    iframe AL Hdel
  icases Obl.fuels_add_nat (D.insert gu) (m₁ := 1) (m₂ := 2) rfl $$ HF with ⟨HF1, HF⟩
  ihave Hpre := stepPre_wit i (D.insert gu) κ ℓ₀ $$ HD HF1 Wl0
  iapply glwp_mupd
  lwp_apply glwp_load curr (DFrac.own Qp.quarter) hl_val(#c) $$ [$Hpre $PtrCurr] with
    ⟨HT, ⟨HD, HW⟩, PtrCurr⟩
  ihave Wc := Wit.creds_singleton κ $$ HW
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
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₁ ∧ m = μ := by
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
      lwp_pures
      rw [beq_self_eq_true]
      lwp_pures
      iapply acquire_end i D γ dq₁ dq₂ ℓ m curr R G my gu κu hgu C $$
        [HT AL CF HD HK Gg Agu Kk Of PtrCurr0 HR HE] HΦ
      iframe ITK GMEt GMEo1 HT AL CF HD HK Gg Agu Kk Of PtrCurr0 HR HE
    · iexfalso
      icombine GMEt1 GMEt0 gives %⟨-, h⟩
      simp at h
  · -- Not my turn: renew the container.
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
    obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ' ∧ m = μ := by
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
    ihave HF := Obl.fuels_erase gu _ _ $$ HF
    ihave HF := Obl.fuels_subset (K' := D) _ (fun z hz => (hDgu z).mpr hz) $$ HF
    imod Obl.new (⊤ \ ↑invN) (.thread i) D D ℓ (2 + 4) $$ [] HK HD with
      ⟨%gu', %hgu', HK, HD, Kgu', Agu', Fgu', #Wgu'⟩
    · iapply Par.le_thread
    icases (Obl.fuel_add gu' ℓ 2 4).mp $$ Fgu' with ⟨F2, F4⟩
    ihave HF := Obl.fuels_insert D gu' ℓ 2 $$ F2 HF
    imod ghostMap_update (some (gu', ℓ, m) : TicketInfo) $$ [GMAt GMEt] with ⟨GMAt, GMEt⟩
    · iframe GMAt GMEt
    icases ghostMapElem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    have hDomt' := dom_insert_same Domt hmy (some (gu', ℓ, m) : TicketInfo)
    have hne : (hl_val(#c) == hl_val(#my)) = false := by simpa using hc
    icases Wc with (Wc | #Dκ)
    · -- A credit of `κ`: the next iteration, by witness induction.
      imodintro
      imod Hclose $$ [Next PtrCurr GMAt GMAo HMt Hc GMEt GMEo1 Kgu'] with -
      · iright
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, m) : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo Hc
        isplitr
        · ipureintro
          exact ⟨hDomt', Domo, hc0, hcn⟩
        iapply BigSepM.bigSepM_insert_delete.mpr
        iframe HMt
        iapply ticketSt_queued γ.γt γ.γo γ.γc gu' ℓ m h $$ GMEt GMEo1 CFl Kgu' Wgu'
      imodintro
      lwp_pures
      rw [hne]
      lwp_if_false
      imod Wit.fuels_decr κ ℓ₀ α _ $$ WFs Wc with ⟨%α₀, %hα, WFs, Fs⟩
      ihave Fs := (bigSepM_witMap D ℓ).mp $$ Fs
      ihave Fs := Obl.fuels_init D 50 ℓ.succ $$ Fs
      icases Obl.fuels_add_nat D (m₁ := 4) (m₂ := 46) rfl $$ Fs with ⟨Fs, -⟩
      ihave HF4 := Obl.fuels_insert D gu' ℓ 4 $$ F4 Fs
      iapply IHα α₀ hα gu' hgu' C $$ [HT AL CF EFs WFs Agu' GMEt0 HD HF4 HK] HΦ
      iframe INV ITK CFl CFl0 Wl0 GMEo0 Wgu' HT AL CF EFs WFs Agu' GMEt0 HD HF4 HK
    · -- `κ` is discharged: the holder has changed, by the outer induction.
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
        iexists n, c, insert tickets (my + 1) (some (gu', ℓ, m) : TicketInfo), obls
        iframe Next PtrCurr GMAt GMAo
        isplitr
        · ipureintro
          exact ⟨hDomt', Domo, hc0, hcn⟩
        isplitl [HMt GMEt GMEo1 Kgu']
        · iapply BigSepM.bigSepM_insert_delete.mpr
          iframe HMt
          iapply ticketSt_queued γ.γt γ.γo γ.γc gu' ℓ m h $$ GMEt GMEo1 CFl Kgu' Wgu'
        · iright
          isplitr
          · ipureintro
            exact hcn'
          iexists ℓ₁, κ₁
          iframe CFl1 Wl1 GMEo1' HE1 Hn1
      imodintro
      lwp_pures
      rw [hne]
      lwp_if_false
      have hν' : (my - c).toNat < ν := by omega
      imod embedFuels_decr Nat.lt_wfRel.wf _ hν' $$ EFs with ⟨EFs, Fs⟩
      ihave Fs := (bigSepM_embedMap D ℓ).mp $$ Fs
      icases (Obl.fuel_add_set D ℓ.succ 50 (50 * ▽)).mp $$ Fs with ⟨Fs, Fsloop⟩
      ihave Fs := Obl.fuels_init D 50 ℓ.succ $$ Fs
      icases Obl.fuels_add_nat D (m₁ := 4) (m₂ := 46) rfl $$ Fs with ⟨Fs, -⟩
      ihave HF4 := Obl.fuels_insert D gu' ℓ 4 $$ F4 Fs
      icases lockLevel_lockLevelLb_valid $$ [CF CFl1] with ⟨CF, %hℓ₁⟩
      · iframe CF CFl1
      iapply IH _ hν' c κ₁ ℓ₁ gu' rfl (by omega) hℓ₁ hgu' C $$
        [HT AL CF EFs Fsloop Agu' GMEt0 HD HF4 HK] HΦ
      iframe INV ITK CFl CFl1 Wl1 GMEo1' Wgu' HT AL CF EFs Fsloop Agu' GMEt0 HD HF4 HK

/-- The loop of `acquire`, by induction on the number of tickets ahead. -/
theorem acquire_loop (X : NextCell S) (i : ThreadId) (D : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (m : Measure) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know) (next curr : Loc) (my : Int) (ν : Nat) :
    AcqLoopSpec X i D γ dq₁ dq₂ ℓ m R P G next curr my ν := by
  induction ν using Nat.strongRecOn with
  | _ ν IH =>
    intro prev κ ℓ₀ gu hν hprev hℓ₀ hgu
    lwp_start
    iintro ⟨#INV, #ITK, #CFl, #CFl0, #Wl0, #GMEo0, #Wgu, AL, CF, EFs, Fsloop, Agu, GMEt0, HD, HF,
      HK⟩ HΦ
    icases Wit.fuels_init κ ℓ₀ $$ Wl0 with ⟨%α, WFs⟩
    imod Wit.fuels_add_map κ ℓ₀ α ∅ D ℓ.succ 50 (Ordinal.lt_succ_iff.mpr hℓ₀) $$ WFs Fsloop
      with WFs
    iapply acquire_loop_inner X i D γ dq₁ dq₂ ℓ m R G next curr my ν prev κ ℓ₀ hν hprev IH α gu
      hgu C $$ [HT AL CF EFs WFs Agu GMEt0 HD HF HK] HΦ
    iframe INV ITK CFl CFl0 Wl0 GMEo0 Wgu HT AL CF EFs WFs Agu GMEt0 HD HF HK

/-- `acquire`, for a lock that keeps `next` by any `X`: the thread `i`, whose children and bill
are `D`, takes a ticket with `faa` and waits in a container at the lock's level `ℓ`; it gets the
unlock obligation `κu`, a new child with the fuel `m` it chooses, the lock token and the
meaning of the protected resource. The fuel of each obligation of `D` is at the layer above
`ℓ`. -/
theorem acquire_spec_with : ∃ μ : Measure, ∀ (X : NextCell S) (m : Measure) (i : ThreadId)
    (D : OblIds) (tl : Val) (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ thKids i D ∗
        (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗ isFairLockWith X tl γ R }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); ⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗
        thKids i (D.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ P G }} := by
  refine ⟨20 + ((50 + 50 * ▽) * ℵ + 50 * ▽), fun X m i D tl γ dq₁ dq₂ ℓ R P _ G => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HK, AL, CF, #IFL⟩ HΦ
  icases (Obl.fuel_add_set D ℓ.succ 20 _).mp $$ Fs with ⟨HF, Fsloop⟩
  ihave HF := Obl.fuels_init D 20 ℓ.succ $$ HF
  unfold isFairLockWith
  icases IFL with ⟨%next, %curr, %htl, #INV, #ITK⟩
  subst htl
  unfold acquire
  lwp_pures
  lwp_bind hl(faa(#next, #1))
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
  imod Obl.new (⊤ \ ↑invN) (.thread i) D D ℓ 12 $$ [] HK HD with
    ⟨%gu, %hgu, HK, HD, Kgu, Agu, Fgu, #Wgu⟩
  · iapply Par.le_thread
  ihave HF := Obl.fuels_insert D gu ℓ 12 $$ Fgu HF
  icases lockLevel_get_lockLevelLb $$ CF with ⟨CF, #CFl⟩
  icases Hc with (⟨%hcn', PtrCurr0, HR⟩ | ⟨%hcn', Hc⟩)
  · -- The lock is free: the unlock obligation, in the container, and the token.
    subst hcn'
    imod Level.finallyI_alloc (G := G) (E := ⊤ \ ↑invN) (.obl gu) ∅ ∅ ℓ m $$ [] Kgu [] with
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
    lwp_let
    lwp_closure
    icases Obl.fuels_add 4 5 _ $$ HF with ⟨HF, -⟩
    iapply acquire_mine i D γ dq₁ dq₂ ℓ m curr R G c gu κu hgu C $$
      [HT AL CF HD HF HK Kgu Agu Kk Of PtrCurr0 HR HU2] HΦ
    iframe ITK GMEt GMEo HT AL CF HD HF HK Agu Kk Of PtrCurr0 HR HU2
    iapply Par.kids_congr _ $$ Kgu
    intro z
    simp
  · -- The lock is taken: wait in the container.
    obtain ⟨hft, Domt'⟩ := dom_insert_succ Domt (by omega) (some (gu, ℓ, m) : TicketInfo)
    obtain ⟨hfo, Domo'⟩ := dom_insert_succ Domo (by omega) (none : Option OblId)
    imod ghostMap_insert (n + 1) (some (gu, ℓ, m) : TicketInfo) hft $$ GMAt with ⟨GMAt, GMEt⟩
    icases ghostMapElem_halves $$ GMEt with ⟨GMEt, GMEt0⟩
    imod ghostMap_insert (n + 1) (none : Option OblId) hfo $$ GMAo with ⟨GMAo, GMEo⟩
    imodintro
    imod Hclose $$ [Next PtrCurr GMAt GMAo HMt Hc GMEt GMEo Kgu] with -
    · iright
      iexists n + 1, c, insert tickets (n + 1) (some (gu, ℓ, m) : TicketInfo),
        insert obls (n + 1) (none : Option OblId)
      iframe Next PtrCurr GMAt GMAo
      isplitr
      · ipureintro
        exact ⟨Domt', Domo', hc0, by omega⟩
      isplitl [HMt GMEt GMEo Kgu]
      · iapply tickets_insert γ.γt γ.γo γ.γc tickets _ hft $$ HMt
        iapply ticketSt_queued γ.γt γ.γo γ.γc gu ℓ m (by omega) $$ GMEt GMEo CFl Kgu Wgu
      · iapply holderSt_mono_n γ.γt γ.γo γ.γc curr R G hcn'
        iright
        isplitr
        · ipureintro
          exact hcn'
        iexact Hc
    imodintro
    lwp_let
    lwp_closure
    icases Obl.fuels_add 4 5 _ $$ HF with ⟨HF, -⟩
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
      obtain ⟨rfl, rfl, rfl⟩ : gu = g ∧ ℓ = ℓ₀ ∧ m = μ := by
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
      iapply acquire_mine i D γ dq₁ dq₂ ℓ m curr R G n gu κ hgu C $$
        [HT AL CF HD HF HK Gg Agu Kk Of PtrCurr0 HR HE] HΦ
      iframe ITK GMEt GMEo0 HT AL CF HD HF HK Gg Agu Kk Of PtrCurr0 HR HE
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
      icases (Obl.fuel_add_set D ℓ.succ _ _).mp $$ Fsloop with ⟨Fs1, Fs2⟩
      imod embedFuels_add_map Nat.lt_wfRel.wf (n - c').toNat ∅ D ℓ.succ (50 + 50 * ▽) $$
        [] Fs1 with EFs
      · iapply embedFuels_init
      iapply acquire_loop X i D γ dq₁ dq₂ ℓ m R G next curr n ((n - c').toNat) c' κ ℓ₀ gu rfl
        hlt' hℓ₀ hgu C $$ [HT AL CF EFs Fs2 Agu GMEt0 HD HF HK] HΦ
      iframe INV ITK CFl CFl0 Wl0 GMEo0 Wgu HT AL CF EFs Fs2 Agu GMEt0 HD HF HK

/-- `acquire`, for the lock that keeps the points-to of `next`. -/
theorem acquire_spec : ∃ μ : Measure, ∀ (m : Measure) (i : ThreadId) (D : OblIds) (tl : Val)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ thKids i D ∗
        (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗ isFairLock tl γ R }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); ⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗
        thKids i (D.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ P G }} :=
  acquire_spec_with.imp fun _ h => h .pointsTo

end Acquire

end Lantana.HeapLang.TicketLock

end
