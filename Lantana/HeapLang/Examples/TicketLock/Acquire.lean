/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock.Specs

/-! # The ticket lock: `acquire`

`acquire_spec` (measure `20 + ((50 + 50 * ▽) * ℵ + 50 * ▽)` at layer `ℓ.succ`), the instance at
`NextCell.pointsTo` of `acquire_spec_with`. The thread takes a ticket with `faa` and waits in a
container at the lock's layer: `acquire_end` moves the unlock obligation up from the container
and takes the lock token, `acquire_mine` is the loop once the ticket is served, and
`acquire_loop` is the loop, by induction on the number of tickets ahead (`embedMap`), with
`acquire_loop_inner`, by induction on the witness of the holder's unlock obligation (`witMap`).
The waiter renews its container at every pass in which the holder has not acquired.

See `Lantana/HeapLang/Examples/TicketLock/Invariant.lean` for the invariant the loop opens.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock

open Iris Iris.BI Iris.Std NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal Lantana.AuthMra
open scoped Iris.Std.PartialMap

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
    ⊢ alwaysI tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
      (γ.γt ↪◯MAP[my + 1]{.discard} (none : TicketInfo)) -∗
      (γ.γo ↪◯MAP[my + 1]{.discard} some κu) -∗
      acqPost Φ i C G γ dq₁ dq₂ ℓ m R -∗ (γ ↪LOCK_AL{dq₁}) -∗ (γ ↪LOCK_CF{dq₂} ℓ) -∗
      thKids i (G.insert gu) -∗ thCarriers i (G.insert gu) -∗
      oblKids gu {κu} -∗ Obl.assigned gu 1 -∗ oblKids κu ∅ -∗ Obl.fuel κu ℓ m -∗
      curr ↦{.own q34} some (vz my) -∗ R -∗
      finallyI eventuallyN κu (1 : Qp).half (released curr my R) -∗
      threadExpr i C hl(#()) -∗ lWP hl(#()) @ i; E {{ Φ }} := by
  iintro #ITK #GMEt #GMEo HΦ AL CF HK HG Kgu Agu Kk Of PtrCurr0 HR HE0 HT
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
  ihave Hacc := fupd_mupd _ _ _ $$ Hacc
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

/-- The loop of `acquire` when its ticket is served and the thread has `curr`'s part. -/
theorem acquire_mine (i : ThreadId) (G : OblIds) (γ : TicketLockName)
    (dq₁ dq₂ : DFrac) (ℓ : Layer) (m : Measure) (R : IProp GF) {r : GF.I} [HasRank R r]
    (E : CoPset) (hE : ↑ticketLockN ⊆ E)
    (C : List ECtxItem) (Φ : Val → IProp GF) (curr : Loc) (my : Int) (gu κu : OblId)
    (hgu : gu ∉ G) :
    ⊢ alwaysI tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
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
  lwp_pures
  lwp_bind hl(!#curr) HT
  icases Obl.fuels_add 1 2 _ $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (G := G.insert gu) (R := ∅) $$ [HT HG HF1 PtrCurr0]
  · iframe HT PtrCurr0
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, PtrCurr0⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_pures
  rw [show (vz my == vz my) = true from beq_self_eq_true _]
  lwp_pures
  iapply acquire_end i G γ dq₁ dq₂ ℓ m R E hE C Φ curr my gu κu hgu $$ ITK GMEt GMEo HΦ AL CF
    HK HG Kgu Agu Kk Of PtrCurr0 HR HE0 HT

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
    ⊢@{IProp GF} alwaysI invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) -∗
      alwaysI tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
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
    ⊢@{IProp GF} alwaysI invN (lockInv X γ.γt γ.γo γ.γc γ.γa next curr R) -∗
      alwaysI tokenN (lockTokenInv γ.γo γ.γk curr R) -∗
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
  lwp_pures
  lwp_bind hl(!#curr) HT
  -- The atomic load, in the lock invariant: it observes the holder's unlock obligation.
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
      lwp_pures
      rw [show (vz my == vz my) = true from beq_self_eq_true _]
      lwp_pures
      iapply acquire_end i G γ dq₁ dq₂ ℓ m R E hE C Φ curr my gu κu hgu $$ ITK GMEt GMEo1 HΦ
        AL CF HK HG Gg Agu Kk Of PtrCurr0 HR HE HT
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
        iapply ticketSt_queued γ.γt γ.γo γ.γc gu' ℓ m (by omega) $$ GMEt GMEo1 CFl Kgu' Wgu'
      imodintro
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_pures
      rw [hne]
      lwp_pures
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
        iapply finallyI_discharged_false $$ HE1 Dκ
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
          iapply ticketSt_queued γ.γt γ.γo γ.γc gu' ℓ m (by omega) $$ GMEt GMEo1 CFl Kgu' Wgu'
        · iunfold holderSt
          iright
          isplitr
          · ipureintro
            exact hcn'
          iexists ℓ₁, κ₁
          iframe CFl1 Wl1 GMEo1' HE1 Hn1
      imodintro
      ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
      lwp_pures
      rw [hne]
      lwp_pures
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
  lwp_pures
  lwp_bind hl(faa(#next, #1)) HT
  -- The atomic FAA, in the lock invariant.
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
        iapply ticketSt_next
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
        iapply ticketSt_queued γ.γt γ.γo γ.γc gu ℓ m (by omega) $$ GMEt GMEo CFl Kgu Wgu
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

end Lantana.HeapLang.Examples.TicketLock
