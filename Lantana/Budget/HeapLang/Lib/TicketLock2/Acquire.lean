/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock2.Acquire
public import Lantana.Budget.HeapLang.Lib.TicketLock2.Specs

/-! # The starvation-free ticket lock paid by units: `acquire`

The specification of `acquire` of `Lantana.HeapLang.TicketLock2` with a unit of a depth in place
of fuel of a measure. The call is paid by a unit of `acquireDepth` for each obligation of the bill
of the thread, in fuel of a layer `L` at or above `ℓ + ω` for a lock of the level `ℓ`. The unlock
obligation `κu` that it returns carries a unit of a depth `d` that the caller chooses, at `ℓ`.

The thread takes the ticket `n + 1` and joins `κu` to its bill. `κu` is made at the layer of its
ticket with the cost of `acquire` and one unit of fuel, which becomes the unit it returns. The spin
is a wait for the obligation of the ticket `n`, the previous holder's, at a lower layer
(`Budget.paid_wait_ind`): the waits of the bill and of `κu` are joined at the layer of the ticket,
and each pass that does not take the lock observes the previous holder's obligation, whose credit
pays the next pass.

## Main statements
`acquireDepth`, `passCost`, `spinCost`, `acquireCost`, `acquire_spin`, `acquire_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLock2.Budgeted
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (IntMap vLock dom_insert_succ dom_insert_same)
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal Iris.Std.PartialMap

/-! ## The depth and the costs -/

/-- The depth of `acquire`, which calls nothing. -/
abbrev acquireDepth : Depth := Depth.above []

/-- The cost of one pass of the spin of `acquire`: the gas of its body. -/
abbrev passCost : Budget.Cost := .gas (Depth.inner [])

/-- The cost of the spin of `acquire`: a wait whose passes each have the gas of the body. -/
abbrev spinCost : Budget.Cost := .wait passCost

/-- The cost of `acquire` for each obligation of the bill: the gas of the code before the spin,
and the spin. -/
abbrev acquireCost : Budget.Cost := .seq passCost spinCost

/-! ## `acquire` -/

section Acquire
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]

/-- The spin of `acquire` for the ticket `my`, paid by a wait for the obligation `κp` of the ticket
`my`, the unlock obligation of the previous holder, below the layer `L` of the funds: a pass in
which `my` is not served observes `κp`, whose credit starts the next pass. When `my` is served,
the thread acknowledges the ticket `my + 1` and takes the holder's half of `curr` and the
protected resource. -/
theorem acquire_spin (L : Layer) (i : ThreadId) (D : OblIds) (next curr : Loc)
    (γ : TicketLockName) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (G : S.Know) (my : Int)
    (κp : OblId) (ℓw : Layer) (h : ℓw < L) :
    l{{ alwaysI 1 invN (lockInv γ.γt γ.γa γ.γc next curr R) ∗
        (γ.γt ↪◯MAP[my]{.discard} κp) ∗ Wit.layer κp ℓw ∗
        (γ.γa ↪◯MAP[my + 1]{.own (Qp.half 1)} false) ∗ thCarriers i D ∗
        Budget.paid D L spinCost }}
      hl(v(&(spin curr my)) #()) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D ∗ curr ↦{.own (Qp.half 1)} hl_val(#my) ∗ P G }} := by
  lwp_start
  iintro ⟨#INV, #GMEtp, #Wp, Ma, HD, HW⟩ HΦ
  imod Budget.paid_wait_ind κp h iprop((γ.γa ↪◯MAP[my + 1]{.own (Qp.half 1)} false) -∗
      thCarriers i D -∗ threadExpr i C hl(v(&(spin curr my)) #()) -∗
      (threadExpr i C (ofVal hl_val(#())) ∗
        (thCarriers i D ∗ curr ↦{.own (Qp.half 1)} hl_val(#my) ∗ P G) -∗ Φ hl_val(#())) -∗
      LWP hl(v(&(spin curr my)) #()) @ G ; i ; ⊤ {{ Φ }}) $$ HW Wp [] with HQ
  · iintro !> IHw
    imodintro
    iintro HGas Ma HD HT HΦ
    ihave HGas := (Budget.paid_gas _).1 $$ HGas
    gas_pures
    lwp_bind hl(!#curr)
    gas_fuel HF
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
      gas_pures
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
      gas_pures
      rw [hne]
      gas_step
      imod IHw $$ Wc with HQ
      iapply HQ $$ Ma HD HT HΦ
  iapply HQ $$ Ma HD HT HΦ

/-- `acquire`: the thread `i`, whose children and bill are `D`, takes a ticket with `faa` and
waits for it; it gets the unlock obligation `κu`, a new child with a unit of the depth `d` it
chooses at the lock's level `ℓ`, the lock token and the meaning of the protected resource. The
call is paid by a unit of `acquireDepth` for each obligation of `D`, in fuel of a layer `L` at or
above `ℓ + ω`, above the layers of all tickets. -/
theorem acquire_spec (L : Layer) (d : Depth) (i : ThreadId) (D : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) (h : ℓ +ₕ ω ≤ L) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know) :
    l{{ thCarriers i D ∗ Budget.unit D L acquireDepth ∗ thKids i D ∗ lockLevel γ.γc dq ℓ ∗
        isFairLock tl γ R }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); ⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗
        thKids i (D.insert κu) ∗ oblKids κu ∅ ∗ Budget.unit {κu} ℓ d ∗ lockLevel γ.γc dq ℓ ∗
        lockToken tl γ κu R ∗ P G }} := by
  lwp_start
  iintro ⟨HD, HB, HK, CF, #IFL⟩ HΦ
  imod Budget.pay acquireCost ⟨Depth.inner_lt_above [], Depth.inner_lt_above []⟩ $$ HB with HP
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HGas, HW⟩
  ihave HGas := (Budget.paid_gas _).1 $$ HGas
  unfold isFairLock
  icases IFL with ⟨%next, %curr, %htl, #INV⟩
  subst htl
  unfold acquire
  gas_pures
  lwp_bind hl(faa(#next, #1))
  gas_fuel HF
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
  -- The unlock obligation, at the layer of its ticket: the cost of `acquire` for the rest of the
  -- code, and one unit of fuel for the unit it returns.
  imod Level.finallyI_alloc (G := G) (E := ⊤ \ ↑invN) (.thread i) D D (tkLayer ℓ (n + 1))
    (acquireCost.measure + 1) $$ [] HK HD with ⟨%κu, %hκu, HK, HD, Kku, Fku, #Wku, ALLOC⟩
  · iapply Par.le_thread
  imod ALLOC $$ %(⊤ \ ↑invN) %0 %eventuallyN %(served curr (n + 1) R) with HU
  icases Level.untilI_frac_split (q₁ := Qp.half 1) (q₂ := Qp.half 1) (Qp.half_add_half 1).symm
    $$ HU with ⟨HU1, HU2⟩
  icases (Obl.fuel_add κu _ _ _).mp $$ Fku with ⟨Fku, Qku⟩
  imod Obl.fuel_extend κu (lt_tkLayer ℓ (t := n + 1) (by omega)) d.unit $$ Qku with Qku
  ihave Qku := (Budget.unit_singleton κu d).2 $$ Qku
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
  -- The gas of `κu` pays with the bill's until the spin.
  ihave Fku := (Budget.paid_singleton κu acquireCost).2 $$ Fku
  icases (Budget.paid_seq _ _).1 $$ Fku with ⟨HGu, HWu⟩
  ihave HGu := (Budget.paid_gas _).1 $$ HGu
  gas_step
  gas_step
  gas_step
  -- The waits of the bill and of `κu`, at the layer of the ticket `n + 1`, above that of `κp`.
  imod Budget.paid_layer_mono (Ordinal.le_of_lt
    (Ordinal.lt_of_lt_of_le (tkLayer_lt_omega ℓ (n + 1)) h)) _ $$ HW with HW
  ihave HW := Budget.paid_insert κu D _ $$ HWu HW
  lwp_apply acquire_spin (tkLayer ℓ (n + 1)) i (D.insert κu) next curr γ R G n κp (tkLayer ℓ0 n)
    (tkLayer_lt_tkLayer hℓ0 (by omega) (by omega)) $$ [$INV $GMEtp $Wp $Ma $HD $HW] with
    ⟨HT, HD, PtrCu, HR⟩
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

end Lantana.HeapLang.TicketLock2.Budgeted

end
