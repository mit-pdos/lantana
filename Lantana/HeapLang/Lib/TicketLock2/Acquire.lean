/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock2.Invariant

/-! # The starvation-free ticket lock: `acquire`

The specification of `acquire`. The thread takes the ticket `n + 1` with `faa` and allocates its
unlock obligation `κu`, at the layer `ℓ + (n + 1)`, with a finally that says that `curr` will
reach `n + 1`. Its waiting is a witness induction on the obligation of the ticket `n`, the unlock
obligation of the previous holder: each unsuccessful pass gives `50` units of fuel at
`ℓ + (n + 1)` to every obligation of the bill. The fuel of the thread's bill is at `ℓ + aleph`,
lowered to `ℓ + ω`, above the layers of all tickets.

## Main statements
`acquire_spin`, `acquire_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock2
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (IntMap vLock dom_insert_succ dom_insert_same)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal Iris.Std.PartialMap

section Acquire
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The waiting of `acquire` for the ticket `my`, by witness induction on the obligation `κp` of
the ticket `my`, the unlock obligation of the previous holder: a pass in which `my` is not served
observes `κp`, whose credit buys the fuel `F` of the next pass. When `my` is served, the thread
acknowledges the ticket `my + 1` and takes the holder's half of `curr` and the protected
resource. -/
theorem acquire_spin (i : ThreadId) (D : OblIds) (next curr : Loc) (γ : TicketLockName)
    (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know) (my : Int) (κp : OblId)
    (ℓw : Layer) (F : OblMap (Layer × Measure))
    (hF : ([∗map] f ↦ lm ∈ F, (Obl.fuel f lm.1 lm.2 : S.iProp)) ⊢ Obl.fuels D 4) (α : Fuel) :
    l{{ alwaysI 1 invN (lockInv γ.γt γ.γa γ.γc next curr R) ∗
        (γ.γt ↪◯MAP[my]{.discard} κp) ∗ Wit.layer κp ℓw ∗
        (γ.γa ↪◯MAP[my + 1]{.own (Qp.half 1)} false) ∗ Wit.fuels κp ℓw α F ∗ thCarriers i D ∗
        Obl.fuels D 4 }}
      hl(v(&(spin curr my)) #()) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ curr ↦{.own (Qp.half 1)} hl_val(#my) ∗ P G }} := by
  induction α using WellFounded.induction Ordinal.lt_wf with
  | h α IH =>
  lwp_start
  iintro ⟨#INV, #GMEtp, #Wp, Ma, WF, HD, HF⟩ HΦ
  lwp_pures
  lwp_bind hl(!#curr)
  -- The atomic load, in the lock invariant: it observes `κp`.
  iinv INV with ⟨%n, %c, %tickets, %acks, Next, PtrCurr, GMAt, GMAa,
    %⟨Domt, Doma, hc0, hcn⟩, HMt, HMa, Hlast⟩ Hclose
  lwp_load $$ Wp with Wc
  lwp_value
  icombine GMAa Ma gives %hla
  have hmy := (Doma (my + 1)).mp (by simp [hla])
  by_cases hc : c = my
  · -- My turn: acknowledge the ticket `my + 1` and take `R`.
    obtain rfl : my = c := hc.symm
    icases Hlast with (⟨%hcn', -⟩ | ⟨%hcn', (⟨Ma2, PtrCu, HR⟩ | #Ha)⟩)
    · iexfalso
      ipureintro
      omega
    rotate_left
    · iexfalso
      icombine Ha Ma gives %⟨-, h⟩
      simp at h
    icases ghostMapElem_combine_halves $$ [Ma Ma2] with ⟨Ma, -⟩
    · iframe Ma Ma2
    imod ghostMap_update true $$ [GMAa Ma] with ⟨GMAa, Ma⟩
    · iframe GMAa Ma
    imod ghostMapElem_persist $$ Ma with #Ma
    imodintro
    imod Hclose $$ [Next PtrCurr GMAt GMAa HMt HMa] with -
    · iexists n, my, tickets, insert acks (my + 1) true
      iframe Next PtrCurr GMAt GMAa HMt
      isplitr
      · ipureintro
        exact ⟨Domt, dom_insert_same Doma hmy true, hc0, hcn⟩
      isplitl [HMa]
      · iapply BigSepM.bigSepM_insert_delete.mpr
        iapply (BigSepM.bigSepM_delete hla).mp $$ HMa
      iright
      isplitr
      · ipureintro
        exact hcn'
      iright
      iexact Ma
    imodintro
    lwp_pures
    lwp_value
    imodintro
    iapply HΦ
    iframe HT HD PtrCu HR
  · -- Not my turn: `κp` is not discharged, and its credit pays the next pass.
    have hne : (hl_val(#c) == hl_val(#my)) = false := by simpa using hc
    icases Wc with (Wc | #Dp)
    rotate_left
    · iexfalso
      icombine GMAt GMEtp gives %hlt
      icases (BigSepM.bigSepM_lookup_acc hlt).mp $$ HMt with ⟨Hp, -⟩
      icases (ticketEntry_iff _ _ _ _ _ _ _ _).mp $$ Hp with ⟨-, (⟨%hp, -⟩ | ⟨%hp, Hu⟩)⟩
      · -- `my` has been served before: its successor `my + 1` would be acknowledged.
        icases (BigSepM.bigSepM_lookup_acc hla).mp $$ HMa with ⟨Ha, -⟩
        icases (ackEntry_iff _ _ _ _).mp $$ Ha with (⟨%ha, #Ht⟩ | %ha | ⟨%ha, -⟩)
        · icombine Ht Ma gives %⟨-, h⟩
          simp at h
        · ipureintro
          omega
        · ipureintro
          omega
      · iapply Level.untilI_discharged_false $$ Hu Dp
    imodintro
    imod Hclose $$ [Next PtrCurr GMAt GMAa HMt HMa Hlast] with -
    · iexists n, c, tickets, acks
      iframe Next PtrCurr GMAt GMAa HMt HMa Hlast
      ipureintro
      exact ⟨Domt, Doma, hc0, hcn⟩
    imodintro
    lwp_pures
    rw [hne]
    lwp_if_false
    imod Wit.fuels_decr κp ℓw α F $$ WF Wc with ⟨%α₀, %hα, WF, Fs⟩
    ihave HF := hF $$ Fs
    iapply IH α₀ hα C $$ [HT WF HD HF Ma] HΦ
    iframe INV GMEtp Wp HT WF HD HF Ma

/-- `acquire`: the thread `i`, whose children and bill are `D`, takes a ticket with `faa` and
waits for it; it gets the unlock obligation `κu`, a new child with the fuel `m` it chooses at the
lock's level `ℓ`, the lock token and the meaning of the protected resource. The fuel of each
obligation of `D` is at the layer `ℓ + aleph`, above the layers of all tickets. -/
theorem acquire_spec : ∃ μ : Measure, ∀ (m : Measure) (i : ThreadId) (D : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g (ℓ +ₕ aleph) μ) ∗ thKids i D ∗
        lockLevel γ.γc dq ℓ ∗ isFairLock tl γ R }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); ⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗
        thKids i (D.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗ lockLevel γ.γc dq ℓ ∗
        lockToken tl γ κu R ∗ P G }} := by
  refine ⟨1, fun m i D tl γ dq ℓ R P _ G => ?_⟩
  lwp_start
  iintro ⟨HD, Fs, HK, CF, #IFL⟩ HΦ
  -- The fuel of the bill, at the layer `ℓ + ω`: `20` for the steps, `1` for the waiting.
  imod Obl.fuel_extend_set D (omega_lt_aleph ℓ) ((20 : Measure) + 1) $$ Fs with Fs
  icases (Obl.fuel_add_set D _ _ _).mp $$ Fs with ⟨HF, Fsw⟩
  ihave HF := Obl.fuels_init D 20 _ $$ HF
  unfold isFairLock
  icases IFL with ⟨%next, %curr, %htl, #INV⟩
  subst htl
  unfold acquire
  lwp_pures
  lwp_bind hl(faa(#next, #1))
  -- The atomic fetch-and-add, in the lock invariant: the ticket `n + 1` and its obligation.
  iinv INV with ⟨%n, %c, %tickets, %acks, Next, PtrCurr, GMAt, GMAa,
    %⟨Domt, Doma, hc0, hcn⟩, HMt, HMa, Hlast⟩ Hclose
  lwp_faa
  lwp_value
  -- The obligation `κp` of the ticket `n`, which the thread waits for.
  obtain ⟨κp, hκp⟩ := Option.isSome_iff_exists.mp ((Domt n).mpr ⟨by omega, by omega⟩)
  icases (BigSepM.bigSepM_lookup_acc hκp).mp $$ HMt with ⟨Hp, HMt⟩
  icases (ticketEntry_iff _ _ _ _ _ _ _ _).mp $$ Hp with ⟨⟨%ℓ0, #GMEtp, #Wp, #CFp⟩, Hp⟩
  ihave HMt := HMt $$ [Hp]
  · iapply (ticketEntry_iff _ _ _ _ _ _ _ _).mpr
    iframe Hp
    iexists ℓ0
    iframe GMEtp Wp CFp
  icases lockLevel_lockLevelLb_valid $$ [CF CFp] with ⟨CF, %hℓ0⟩
  · iframe CF CFp
  icases lockLevel_get_lockLevelLb $$ CF with ⟨CF, #CFl⟩
  imod Level.finallyI_alloc (G := G) (E := ⊤ \ ↑invN) (.thread i) D D (tkLayer ℓ (n + 1))
    ((12 + 50 * ▽) + 1) $$ [] HK HD with ⟨%κu, %hκu, HK, HD, Kku, Fku, #Wku, ALLOC⟩
  · iapply Par.le_thread
  imod ALLOC $$ %(⊤ \ ↑invN) %0 %eventuallyN %(served curr (n + 1) R) with HU
  icases Level.untilI_frac_split (q₁ := Qp.half 1) (q₂ := Qp.half 1) (Qp.half_add_half 1).symm
    $$ HU with ⟨HU1, HU2⟩
  icases (Obl.fuel_add κu _ _ _).mp $$ Fku with ⟨Fku, Qku⟩
  imod Obl.fuel_extend κu (lt_tkLayer ℓ (t := n + 1) (by omega)) m $$ Qku with Qku
  obtain ⟨hft, Domt'⟩ := dom_insert_succ Domt (by omega) κu
  obtain ⟨hfa, Doma'⟩ := dom_insert_succ Doma (by omega) false
  imod ghostMap_insert_persist (n + 1) κu hft $$ GMAt with ⟨GMAt, #GMEtu⟩
  imod ghostMap_insert (n + 1) false hfa $$ GMAa with ⟨GMAa, Ma⟩
  icases ghostMapElem_halves $$ Ma with ⟨Ma, Ma2⟩
  imodintro
  imod Hclose $$ [Next PtrCurr GMAt GMAa HMt HMa Hlast HU2 Ma2] with -
  · iexists n + 1, c, insert tickets (n + 1) κu, insert acks (n + 1) false
    iframe Next PtrCurr GMAt GMAa
    isplitr
    · ipureintro
      exact ⟨Domt', Doma', hc0, by omega⟩
    isplitl [HMt HU2]
    · iapply (BigSepM.bigSepM_insert hft).mpr
      isplitl [HU2]
      · iapply (ticketEntry_iff _ _ _ _ _ _ _ _).mpr
        isplitr
        · iexists ℓ
          iframe GMEtu Wku CFl
        · iright
          iframe HU2
          ipureintro
          omega
      · iapply BigSepM.bigSepM_impl $$ HMt
        imodintro
        iintro %t %κ %_ H
        iapply ticketEntry_take _ _ _ _ _ (show n ≤ n + 1 by omega) $$ H
    icases Hlast with (⟨%hcn', PtrCu, HR⟩ | ⟨%hcn', Hl⟩)
    · -- The lock was free: the new ticket is the next one.
      subst hcn'
      isplitl [HMa]
      · iapply (BigSepM.bigSepM_insert hfa).mpr
        isplitr
        · iapply (ackEntry_iff _ _ _ _).mpr
          iright
          ileft
          ipureintro
          rfl
        · iapply BigSepM.bigSepM_impl $$ HMa
          imodintro
          iintro %t %a %_ H
          iapply ackEntry_take _ (show c ≤ c + 1 by omega) $$ H
      iright
      isplitr
      · ipureintro
        omega
      ileft
      iframe Ma2 PtrCu HR
    · isplitl [HMa Ma2]
      · iapply (BigSepM.bigSepM_insert hfa).mpr
        isplitl [Ma2]
        · iapply (ackEntry_iff _ _ _ _).mpr
          iright
          iright
          iframe Ma2
          ipureintro
          omega
        · iapply BigSepM.bigSepM_impl $$ HMa
          imodintro
          iintro %t %a %_ H
          iapply ackEntry_take _ (show n ≤ n + 1 by omega) $$ H
      iright
      isplitr
      · ipureintro
        omega
      iexact Hl
  imodintro
  -- The fuel of the steps: `12` from `κu` too; the waiting's, `50 * ▽` per obligation of the bill.
  icases (Obl.fuel_add κu _ _ _).mp $$ Fku with ⟨Fku, Fkw⟩
  ihave HF := Obl.fuels_insert D κu _ 12 $$ Fku HF
  lwp_let
  lwp_closure
  icases Obl.fuels_add 4 5 _ $$ HF with ⟨HF, -⟩
  -- The witness induction on `κp`, at `ℓ0 + n < ℓ + (n + 1)`.
  imod Obl.fuel_extend_set D (tkLayer_lt_omega ℓ (n + 1)) (50 * ▽) $$ Fsw with Fsw
  ihave Fsw := (OblIds.bigSepS_insert
    (Φ := fun g => Obl.fuel g (tkLayer ℓ (n + 1)) (50 * ▽)) hκu).2 $$ [Fkw Fsw]
  · iframe Fkw Fsw
  icases Wit.fuels_init κp (tkLayer ℓ0 n) $$ Wp with ⟨%α, WF⟩
  imod Wit.fuels_add_map κp (tkLayer ℓ0 n) α ∅ (D.insert κu) (tkLayer ℓ (n + 1)) 50
    (tkLayer_lt_tkLayer hℓ0 (by omega) (by omega)) $$ WF Fsw with WF
  have hF : ([∗map] f ↦ lm ∈ ((∅ : OblMap (Layer × Measure)) ∪
      (FiniteMap.ofSet (tkLayer ℓ (n + 1), (50 : Measure)) (D.insert κu) :
        OblMap (Layer × Measure))), (Obl.fuel f lm.1 lm.2 : S.iProp)) ⊢
      Obl.fuels (D.insert κu) 4 := by
    rw [OblMap.empty_union]
    refine (BigSepM.bigSepM_ofSet (fun f (lm : Layer × Measure) => (Obl.fuel f lm.1 lm.2 : S.iProp))
      (D.insert κu) _).1.trans ?_
    refine (Obl.fuels_init _ 50 _).trans ?_
    exact (Obl.fuels_add_nat _ (m₁ := 4) (m₂ := 46) rfl).trans sep_elim_left
  lwp_apply acquire_spin i (D.insert κu) next curr γ R G n κp (tkLayer ℓ0 n) _ hF α $$
    [$INV $GMEtp $Wp $Ma $WF $HD $HF] with ⟨HT, HD, PtrCu, HR⟩
  iapply HΦ $$ %κu
  unfold lockToken
  iframe HT HK HD Kku Qku CF HR
  isplitr
  · ipureintro
    exact hκu
  iexists next, curr, n
  iframe PtrCu GMEtu HU1
  ipureintro
  rfl

end Acquire

end Lantana.HeapLang.TicketLock2

end
