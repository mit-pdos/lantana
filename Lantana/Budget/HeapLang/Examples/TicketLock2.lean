/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2
public import Lantana.Budget.HeapLang.ProofMode

/-! # A starvation-free ticket lock, with units

The specifications of `Lantana.HeapLang.Examples.TicketLock2` with `Budget.unit` in place of a
measure.  `acquire` runs at the wait levels whose funds are above the tickets of the lock, and
returns one unit of fuel of the unlock obligation at the level of the lock.  The unlock obligation
is at the layer of its ticket, which need not be the funds of a wait level: the bill of the spin
loop is paid at that layer (`Budget.fuel_wait_ind`).
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

/-! ## Fuel at a layer that is not the funds of a wait level -/

namespace Lantana.WaitLevel

open Ordinals

/-- The funds of the wait level `0` are at or below every positive layer. -/
theorem fundLayer_zero_le {L : Layer} (h : 0 < L) : WaitLevel.fundLayer 0 ≤ L := by
  unfold fundLayer
  rw [Ordinal.mul_zero, Ordinal.zero_add, Ordinal.one_eq_succ_zero]
  exact Ordinal.succ_le_of_lt h

end Lantana.WaitLevel

namespace Lantana.Budget

open Iris Iris.BI Iris.ProofMode
open scoped Lantana.Measure Ordinals.Ordinal

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] {G : OblIds}

/-- A paid cost is fuel at any layer at or below the funds. -/
theorem paid_fuel {w : WaitLevel} {L : Layer} (h : L ≤ w.fundLayer) (κ : Cost) :
    paid (GF := GF) G w κ ⊢ |==> [∗set] g ∈ G, Obl.fuel g L κ.measure :=
  Obl.fuel_layer_mono_set G κ.measure h

/-- Fuel at a layer at or above the funds of the wait level `v` pays a cost at `v`. -/
theorem fuel_paid {v : WaitLevel} {L : Layer} (h : v.fundLayer ≤ L) (κ : Cost) :
    ([∗set] g ∈ G, Obl.fuel (GF := GF) g L κ.measure) ⊢ |==> paid G v κ :=
  Obl.fuel_layer_mono_set G κ.measure h

/-- A wait for the obligation `k`, paid by fuel at a layer `L` above it, such as the layer of a new
obligation: each pass has the gas of code of any size at a wait level whose funds are at or
below `L`. -/
theorem fuel_wait_ind (k : OblId) {ℓ L : Layer} (h : ℓ < L) {v : WaitLevel}
    (hv : v.fundLayer ≤ L) (Q : IProp GF) {d : Depth} :
    ([∗set] g ∈ G, Obl.fuel g L (Cost.wait (.gas d)).measure) ⊢ Wit.layer k ℓ -∗
      □ ((Wit.cred k 1 ==∗ Q) ==∗ gas G v d ℵ -∗ Q) -∗ |==> Q := by
  have hsplit : ([∗set] g ∈ G, Obl.fuel (GF := GF) g L (Cost.wait (.gas d)).measure) ⊢
      ([∗set] g ∈ G, Obl.fuel g L ((Cost.gas d).measure * ▽)) ∗
        [∗set] g ∈ G, Obl.fuel g L (Cost.gas d).measure :=
    (Obl.fuel_add_set G L _ _).1
  iintro HF #Wl #IH
  icases hsplit $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ G L (Cost.gas d).measure iprop(gas G v d ℵ -∗ Q) h $$ [HFw] with HP
  · isplitl []
    · imodintro
      iintro H
      iapply IH
      iintro Hc
      imod H $$ Hc with ⟨HF, HP⟩
      imod fuel_paid hv _ $$ HF with HF
      imodintro
      iapply HP
      iapply (paid_gas d).1 $$ HF
    · isplitl []
      · iexact Wl
      · iexact HFw
  imod fuel_paid hv _ $$ HF with HF
  imodintro
  iapply HP
  iapply (paid_gas d).1 $$ HF

end Lantana.Budget

namespace Lantana.HeapLang.Examples.TicketLock2.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Iris.Std (get? insert delete)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depths of `init`, `acquire` and `release`: they call nothing. -/
abbrev initDepth : Depth := Depth.above []
abbrev acquireDepth : Depth := Depth.above []
abbrev releaseDepth : Depth := Depth.above []

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [TicketLock2G GF]
  [FairChoices Idx]

theorem init_spec (w : WaitLevel) (lc : Fuel) (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G w initDepth }}}
        hl(v(&init) #()) @ i
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(v(&tl)) ∗ £ₒ lc ∗
        thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
        (∀ (E : CoPset) (R : IProp GF), R -∗ |={E}=>m isFairLock tl γ R) }}} := by
  iintro %Φ !> ⟨HT, HG, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold init
  gas_step
  lwp_expr_simp
  lwp_bind hl(ref(#0)) HT
  gas_fuel HF1
  iapply lwp_alloc (o := 0) (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %curr ⟨HT, ⟨-, HG, -⟩, Hcurr, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_bind hl(ref(#0)) HT
  gas_fuel HF1
  iapply lwp_alloc (o := 0) (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %next ⟨HT, ⟨-, HG, -⟩, Hnext, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step with Hlc : lc
  imod Obl.new_discharged ⊤ (tkLayer ℓ 0) with ⟨%κ, #Dκ, #Wκ⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Int) (V := OblId) (H := IntMap) with ⟨%γt, GMt⟩
  imod ghost_map_insert_persist 0 κ (Iris.Std.LawfulPartialMap.get?_empty _) $$ GMt
    with ⟨GMt, #Mt⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Int) (V := Bool) (H := IntMap) with ⟨%γa, GMa⟩
  imod ghost_map_insert_persist 0 true (Iris.Std.LawfulPartialMap.get?_empty _) $$ GMa
    with ⟨GMa, #Ma⟩
  imod lockLevel_alloc (GF := GF) ℓ with ⟨%γc, CF⟩
  ihave #CFl := lockLevelLb_of_lockLevel γc _ ℓ $$ CF
  icases (pointsTo_halves curr _).mp $$ Hcurr with ⟨Hc1, Hc2⟩
  iapply lwp_value'
  iapply HΦ $$ %_ %⟨γt, γa, γc⟩
  iframe HT Hlc HG
  isplitl [CF]
  · unfold ownFairLockLevel
    iexact CF
  iintro %E %R HR
  imod alwaysI_alloc (E := E) (N := invN) (P := lockInv γt γa γc next curr R)
    $$ [Hnext Hc1 Hc2 GMt GMa HR] with #HA
  · inext
    unfold lockInv
    iexists 0, 0, insert ∅ 0 κ, insert ∅ 0 true
    iframe Hnext Hc1 GMt GMa
    isplitr
    · ipureintro
      intro t
      simp only [Iris.Std.LawfulPartialMap.get?_insert, Iris.Std.LawfulPartialMap.get?_empty]
      split <;> simp
    isplitr
    · ipureintro
      omega
    isplitr
    · ipureintro
      intro t
      simp only [Iris.Std.LawfulPartialMap.get?_insert, Iris.Std.LawfulPartialMap.get?_empty]
      split
      · subst_vars
        simp
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        omega
    isplitr
    · iapply (BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)).mpr
      isplitl
      · unfold ticketEntry
        isplitl
        · iexists ℓ
          iframe Mt Wκ CFl
        · ileft
          isplit
          · ipureintro
            omega
          · iexact Dκ
      · iapply BigSepM.bigSepM_empty.mpr
        iempintro
    isplitr
    · iapply (BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)).mpr
      isplitl
      · unfold ackEntry
        ileft
        isplit
        · ipureintro
          omega
        · iexact Ma
      · iapply BigSepM.bigSepM_empty.mpr
        iempintro
    ileft
    isplit
    · ipureintro
      rfl
    · iframe
  imodintro
  unfold isFairLock
  iexists next, curr
  isplit
  · ipureintro
    rfl
  · iexact HA

/-- One pass of the spin loop of `acquire` for the ticket `my`, with the gas of its bill: when
`my` is served, the thread acknowledges its ticket `my + 1` and takes `R`; otherwise the pass
observes `κp` (the unlock obligation of the previous holder), whose credit starts the next pass. -/
theorem acquire_spin (v : WaitLevel) (i : ThreadId) (C : List ECtxItem) (G : OblIds)
    (next curr : Loc) (γ : TicketLockName) (R : IProp GF) (my : Int) (κp κu : OblId) (ℓw : Layer)
    (lc : Fuel) (Φ : Val → IProp GF) :
    alwaysI invN (lockInv γ.γt γ.γa γ.γc next curr R) ⊢
      (γ.γt ↪◯MAP[my]{.discard} κp) -∗ Wit.layer κp ℓw -∗
      (γ.γt ↪◯MAP[my + 1]{.discard} κu) -∗
      (Wit.cred κp 1 ==∗ ((γ.γa ↪◯MAP[my + 1]{half} false) -∗
        threadExpr i C hl(v(&(spin curr my)) #()) -∗ thCarriers i G -∗
        (threadExpr i C hl(#()) -∗ £ₒ lc -∗ thCarriers i G -∗ curr ↦{half} some (vInt my) -∗
          R -∗ Φ hl_val(#())) -∗
        lWP hl(v(&(spin curr my)) #()) @ i {{ Φ }})) -∗
      Budget.gas G v (Depth.inner []) ℵ -∗ (γ.γa ↪◯MAP[my + 1]{half} false) -∗
      threadExpr i C hl(v(&(spin curr my)) #()) -∗ thCarriers i G -∗
      (threadExpr i C hl(#()) -∗ £ₒ lc -∗ thCarriers i G -∗ curr ↦{half} some (vInt my) -∗
        R -∗ Φ hl_val(#())) -∗
      lWP hl(v(&(spin curr my)) #()) @ i {{ Φ }} := by
  iintro #Hinv #Mtp #Wp #Mtu IH HGas Ma HT HG HΦ
  gas_step with Hc : 1
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  ihave Hacc := alwaysI_acc (E := ⊤) (N := invN) (P := lockInv γ.γt γ.γa γ.γc next curr R)
    (fun _ _ => CoPset.mem_full) $$ Hinv
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hi, Hclose⟩
  iapply lwp_credit_later $$ Hc
  inext
  iunfold lockInv at Hi
  icases Hi with ⟨%n, %c, %tickets, %acks, Hnext, Hcurr, ⟨GMt, GMa⟩, %hdom, %hc, %hdomt, HMt,
    HMa, Hlast⟩
  gas_fuel HF1
  iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := {κp}) $$ [HT HG HF1 Hcurr]
  · iframe HT Hcurr
    iapply stepPre_wit $$ HG HF1 Wp
  iintro ⟨HT, ⟨-, HG, HW⟩, Hcurr⟩
  ihave %LUa := ghost_map_lookup $$ GMa Ma
  by_cases hmy : c = my
  · subst hmy
    ihave %LUt := ghost_map_lookup $$ GMt Mtu
    have hcn : c + 1 ≤ n := ((hdomt (c + 1)).mp (by simp [LUt])).2
    icases Hlast with (⟨%hcn', -⟩ | ⟨%hcn', (⟨Ma2, Hcurr2, HR⟩ | #Ha)⟩)
    · exact absurd hcn' (by omega)
    rotate_left
    · iexfalso
      ihave %h := ghost_map_elem_agree $$ [Ma Ha]
      · iframe Ma
        iexact Ha
      simp at h
    ihave Mfull := (ghostMapElem_halves _ _ _).mpr $$ [Ma Ma2]
    · iframe
    imod ghost_map_update true $$ GMa Mfull with ⟨GMa, Mfull⟩
    imod ghost_map_elem_persist $$ Mfull with #Ma'
    imod Hclose $$ [Hnext Hcurr GMt GMa HMt HMa] with -
    · inext
      iunfold lockInv
      iexists n, c, tickets, insert acks (c + 1) true
      iframe Hnext Hcurr GMt GMa HMt
      isplitr
      · ipureintro
        intro t
        rw [hdom t, Iris.Std.LawfulPartialMap.get?_insert]
        split
        · subst_vars
          simp [LUa]
        · rfl
      isplitr
      · ipureintro
        exact hc
      isplitr
      · ipureintro
        exact hdomt
      isplitl [HMa]
      · iapply BigSepM.bigSepM_insert_delete.mpr
        iapply (BigSepM.bigSepM_delete LUa).mp $$ HMa
      iright
      isplit
      · ipureintro
        omega
      · iright
        iexact Ma'
    imodintro
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    simp only [beq_self_eq_true]
    gas_step with Hlc : lc
    iapply lwp_value'
    iapply HΦ $$ HT Hlc HG Hcurr2 HR
  · icases Wit.creds_singleton κp $$ HW with (Hcr | #Hd)
    rotate_left
    · iexfalso
      ihave %LUp := ghost_map_lookup $$ GMt Mtp
      icases (BigSepM.bigSepM_delete LUp).mp $$ HMt with ⟨Hp, -⟩
      icases (ticketEntry_iff _ _ _ _ _ _ _ _).mp $$ Hp with ⟨-, (⟨%hp, -⟩ | ⟨%hp, Hu⟩)⟩
      · icases (BigSepM.bigSepM_delete LUa).mp $$ HMa with ⟨Ha, -⟩
        icases (ackEntry_iff _ _ _ _).mp $$ Ha with (⟨%ha, #Ht⟩ | %ha | ⟨%ha, -⟩)
        · ihave %h := ghost_map_elem_agree $$ [Ma Ht]
          · iframe Ma
            iexact Ht
          simp at h
        · exact absurd ha (by omega)
        · exact absurd ha.1 (by omega)
      · iunfold finallyI at Hu
        iapply untilI_discharged_false $$ Hu Hd
    imod Hclose $$ [Hnext Hcurr GMt GMa HMt HMa Hlast] with -
    · inext
      iunfold lockInv
      iexists n, c, tickets, acks
      iframe Hnext Hcurr GMt GMa HMt HMa Hlast
      ipureintro
      exact ⟨hdom, hc, hdomt⟩
    imodintro
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    gas_step
    rw [show (vInt c == vInt my) = false by simp [hmy]]
    gas_step
    imod IH $$ Hcr with HP
    iapply HP $$ Ma HT HG HΦ

/-- Acquiring, at the wait levels whose funds are above the tickets of the lock: the thread
takes the ticket `my` and spins until it is served.  Its unlock obligation `κu`, a new child at
the layer `ℓ + (my + 1)` registered at the ticket `my + 1`, pays for its part of the spinning at
that layer, and comes back with one unit of fuel at the level `ℓ` of the lock. -/
theorem acquire_spec (w : WaitLevel) (lc : Fuel) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) (h : ℓ +ₕ ω ≤ w.fundLayer) (R : IProp GF)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G w acquireDepth ∗ ownFairLockLevel γ ℓ dq ∗ isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ 1 ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, CF, #Hfl⟩ HΦ
  imod Budget.pay (.seq (.gas (Depth.inner []))
      (.seq (.gas (Depth.inner [])) (.wait (.gas (Depth.inner [])))))
    ⟨Depth.inner_lt_above [], Depth.inner_lt_above [], Depth.inner_lt_above []⟩ $$ HB with HP
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HGas, HP⟩
  ihave HGas := (Budget.paid_gas _).1 $$ HGas
  unfold isFairLock
  icases Hfl with ⟨%next, %curr, %htl, #Hinv⟩
  subst htl
  unfold acquire
  gas_step with Hc : 1
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(faa(#next, #1)) HT
  gas_fuel HF1
  ihave Hacc := alwaysI_acc (E := ⊤) (N := invN) (P := lockInv γ.γt γ.γa γ.γc next curr R)
    (fun _ _ => CoPset.mem_full) $$ Hinv
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hi, Hclose⟩
  iapply lwp_credit_later $$ Hc
  inext
  iunfold lockInv at Hi
  icases Hi with ⟨%n, %c, %tickets, %acks, Hnext, Hcurr, ⟨GMt, GMa⟩, %hdom, %hc, %hdomt, HMt,
    HMa, Hlast⟩
  iapply lwp_faa (o := 0) (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hnext]
  · iframe HT Hnext
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨-, HG, -⟩, Hnext⟩
  iclear HGas
  obtain ⟨κp, hκp⟩ := Option.isSome_iff_exists.mp ((hdomt n).mpr ⟨by omega, by omega⟩)
  icases (BigSepM.bigSepM_delete hκp).mp $$ HMt with ⟨Hp, HMt⟩
  icases (ticketEntry_iff _ _ _ _ _ _ _ _).mp $$ Hp with ⟨⟨%ℓ0, #Mtp, #Wp, #CFp⟩, Hp⟩
  ihave HMt : bigSepM (M := IntMap) (fun t κ => ticketEntry γ.γt γ.γc curr R c n t κ) tickets
    $$ [Hp HMt]
  · iapply (BigSepM.bigSepM_delete hκp).mpr
    iframe HMt
    iapply (ticketEntry_iff _ _ _ _ _ _ _ _).mpr
    iframe Hp
    iexists ℓ0
    iframe Mtp Wp CFp
  icases lockLevel_lockLevelLb_valid _ _ _ _ $$ CF CFp with ⟨CF, %hℓ0⟩
  icases lockLevel_get_lb _ _ _ $$ CF with ⟨CF, #CFl⟩
  imod untilI_alloc (E := ⊤ \ ↑invN) (.thread i) G G (tkLayer ℓ (n + 1))
    ((Budget.Cost.gas (Depth.inner [])).measure +
      (Budget.Cost.wait (.gas (Depth.inner []))).measure + 1)
    $$ [] HK HG with ⟨%κu, %hκu, HK, HG, Kκu, Fκu, #Wκu, A⟩
  · iapply Par.le_thread
  imod A $$ %(⊤ \ ↑invN) %eventuallyN %iprop(True) %iprop(curr ↦{half} some (vInt (n + 1)) ∗ R) []
    with U
  · inext
    ipureintro
    trivial
  icases untilI_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half) (Qp.half_add_half 1).symm
    $$ U with ⟨U1, U2⟩
  icases (Obl.fuel_add κu _ _ _).mp $$ Fκu with ⟨Fκu, Qκu⟩
  imod Obl.fuel_layer_mono κu 1
    (Ordinals.Ordinal.le_of_lt (lt_tkLayer ℓ (t := n + 1) (by omega))) $$ Qκu with Qκu
  have hnt : get? tickets (n + 1) = none := by
    cases h : get? tickets (n + 1) with
    | none => rfl
    | some _ =>
      have := ((hdomt (n + 1)).mp (by simp [h])).2
      omega
  have hna : get? acks (n + 1) = none := by
    cases h : get? acks (n + 1) with
    | none => rfl
    | some _ =>
      have := ((hdomt (n + 1)).mp ((hdom (n + 1)).mpr (by simp [h]))).2
      omega
  imod ghost_map_insert_persist (n + 1) κu hnt $$ GMt with ⟨GMt, #Mtu⟩
  imod ghost_map_insert (n + 1) false hna $$ GMa with ⟨GMa, Ma⟩
  icases (ghostMapElem_halves _ _ _).mp $$ Ma with ⟨Ma1, Ma2⟩
  imod Hclose $$ [Hnext Hcurr GMt GMa HMt HMa Hlast U2 Ma2] with -
  · inext
    iunfold lockInv
    iexists n + 1, c, insert tickets (n + 1) κu, insert acks (n + 1) false
    iframe Hnext Hcurr GMt GMa
    isplitr
    · ipureintro
      intro t
      rw [Iris.Std.LawfulPartialMap.get?_insert, Iris.Std.LawfulPartialMap.get?_insert]
      split
      · simp
      · exact hdom t
    isplitr
    · ipureintro
      omega
    isplitr
    · ipureintro
      intro t
      rw [Iris.Std.LawfulPartialMap.get?_insert]
      split
      · subst_vars
        simp only [Option.isSome_some, true_iff]
        omega
      · rw [hdomt t]
        omega
    isplitl [HMt U2]
    · iapply (BigSepM.bigSepM_insert hnt).mpr
      isplitl [U2]
      · iapply (ticketEntry_iff _ _ _ _ _ _ _ _).mpr
        isplitr
        · iexists ℓ
          iframe Mtu Wκu CFl
        · iright
          isplit
          · ipureintro
            omega
          · iunfold finallyI
            iexact U2
      · iapply BigSepM.bigSepM_mono (fun _ => ticketEntry_take _ _ _ _ _ (by omega)) $$ HMt
    icases Hlast with (⟨%hcn, Hcurr2, HR⟩ | ⟨%hcn, Hl⟩)
    · isplitl [HMa]
      · iapply (BigSepM.bigSepM_insert hna).mpr
        isplitr
        · iapply (ackEntry_iff _ _ _ _).mpr
          iright
          ileft
          ipureintro
          omega
        · iapply BigSepM.bigSepM_mono (fun _ => ackEntry_take _ (by omega)) $$ HMa
      iright
      isplit
      · ipureintro
        omega
      · ileft
        subst hcn
        iframe
    · isplitl [HMa Ma2]
      · iapply (BigSepM.bigSepM_insert hna).mpr
        isplitl [Ma2]
        · iapply (ackEntry_iff _ _ _ _).mpr
          iright
          iright
          isplit
          · ipureintro
            omega
          · iexact Ma2
        · iapply BigSepM.bigSepM_mono (fun _ => ackEntry_take _ (by omega)) $$ HMa
      iright
      isplit
      · ipureintro
        omega
      · iexact Hl
  imodintro
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  have hL : tkLayer ℓ (n + 1) ≤ w.fundLayer :=
    Ordinals.Ordinal.le_of_lt
      (Ordinals.Ordinal.lt_of_lt_of_le (tkLayer_lt_omega ℓ (n + 1)) h)
  have hv : WaitLevel.fundLayer 0 ≤ tkLayer ℓ (n + 1) :=
    WaitLevel.fundLayer_zero_le (Ordinals.Ordinal.lt_of_le_of_lt (Ordinals.Ordinal.zero_le ℓ)
      (lt_tkLayer ℓ (t := n + 1) (by omega)))
  icases (Obl.fuel_add κu _ _ _).mp $$ Fκu with ⟨Fκg, Fκw⟩
  icases (Budget.paid_seq _ _).1 $$ HP with ⟨HGas, HW⟩
  imod Budget.paid_fuel hL _ $$ HGas with HGas
  ihave HGas := (OblIds.bigSepS_insert hκu).mpr $$ [Fκg HGas]
  · iframe
  imod Budget.fuel_paid hv _ $$ HGas with HGas
  ihave HGas := (Budget.paid_gas _).1 $$ HGas
  imod Budget.paid_fuel hL _ $$ HW with HW
  ihave HW := (OblIds.bigSepS_insert hκu).mpr $$ [Fκw HW]
  · iframe
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  imod Budget.fuel_wait_ind κp (tkLayer_lt_tkLayer hℓ0 (by omega) (by omega)) hv
    iprop((γ.γa ↪◯MAP[n + 1]{half} false) -∗
      threadExpr i C hl(v(&(spin curr n)) #()) -∗ thCarriers i (G.insert κu) -∗
      (threadExpr i C hl(#()) -∗ £ₒ lc -∗ thCarriers i (G.insert κu) -∗
        curr ↦{half} some (vInt n) -∗ R -∗ Φ hl_val(#())) -∗
      lWP hl(v(&(spin curr n)) #()) @ i {{ Φ }}) $$ HW Wp [] with HQ
  · imodintro
    iintro IH
    imodintro
    iintro HGas
    iapply acquire_spin 0 i C (G.insert κu) next curr γ R n κp κu (tkLayer ℓ0 n) lc Φ
      $$ Hinv Mtp Wp Mtu IH HGas
  iapply HQ $$ Ma1 HT HG [HΦ HK Kκu Qκu CF U1]
  iintro HT Hlc HG Hcurr2 HR
  iapply HΦ $$ %κu
  iframe HT Hlc HK HG Kκu Qκu CF HR
  isplitr
  · ipureintro
    exact hκu
  unfold lockToken
  iexists next, curr, n
  isplit
  · ipureintro
    rfl
  · iunfold finallyI
    iframe Hcurr2 Mtu U1

/-- Releasing: the holder increments `curr` (its half and the invariant's), which serves the
next ticket: its unlock obligation `κu` is discharged with `curr ↦ u + 1` and `R`, and the next
ticket's thread, if any, finds the lock free with its acknowledgement pending. -/
theorem release_spec (w : WaitLevel) (lc : Fuel) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) (κu : OblId) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G w releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken tl γ κu R ∗ R ∗
          isFairLock tl γ R }}}
        hl(v(&release) v(&tl)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, %hκu, Kκu, Htok, HR, #Hfl⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold lockToken
  icases Htok with ⟨%next, %curr, %u, %htl, Hcu, #Mtu, Uu⟩
  subst htl
  unfold isFairLock
  icases Hfl with ⟨%next', %curr', %htl', #Hinv⟩
  obtain ⟨rfl, rfl⟩ : next = next' ∧ curr = curr' := by
    simpa only [Val.pair.injEq, Val.lit.injEq, BaseLit.loc.injEq] using htl'
  unfold release
  gas_step with Hc : Ordinals.Ordinal.ofNat (1 + 1)
  lwp_expr_simp
  gas_step
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(!#curr) HT
  gas_fuel HF1
  iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hcu]
  · iframe HT Hcu
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨-, HG, -⟩, Hcu⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  lwp_bind hl(#curr ← v(&(vInt (u + 1)))) HT
  gas_fuel HF1
  ihave Hacc := alwaysI_acc (E := ⊤) (N := invN) (P := lockInv γ.γt γ.γa γ.γc next curr R)
    (fun _ _ => CoPset.mem_full) $$ Hinv
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hi, Hclose⟩
  icases (tlc_split_nat 1 1).mp $$ Hc with ⟨Hc1, Hc2⟩
  iapply lwp_credit_later_nat $$ Hc1
  inext
  iunfold lockInv at Hi
  icases Hi with ⟨%n, %c, %tickets, %acks, Hnext, Hcurr, ⟨GMt, GMa⟩, %hdom, %hc, %hdomt, HMt,
    HMa, Hlast⟩
  icombine Hcurr Hcu gives %hcu
  obtain rfl : c = u := by simpa using hcu.2
  ihave Hfull := (pointsTo_halves curr _).mpr $$ [Hcurr Hcu]
  · iframe
  iapply lwp_store (o := lc) (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hfull]
  · iframe HT Hfull
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨Hlc, HG, -⟩, Hfull⟩
  icases (pointsTo_halves curr _).mp $$ Hfull with ⟨Hcurr, Hcu⟩
  ihave %LUt := ghost_map_lookup $$ GMt Mtu
  icases (BigSepM.bigSepM_delete LUt).mp $$ HMt with ⟨Hu, HMt⟩
  icases (ticketEntry_iff _ _ _ _ _ _ _ _).mp $$ Hu with ⟨Hu1, (⟨%hu, -⟩ | ⟨%hu, Uu2⟩)⟩
  · exact absurd hu.2 (by omega)
  icases Hlast with (⟨%hcn, -⟩ | ⟨%hcn, (⟨-, Hcurr', -⟩ | #Ha)⟩)
  · exact absurd hcn (by omega)
  · iexfalso
    icombine Hcurr Hcurr' gives %h
    simp only [Option.some.injEq, Val.lit.injEq, BaseLit.int.injEq] at h
    exact absurd h.2 (by omega)
  ihave U : finallyI eventuallyN κu 1 iprop(curr ↦{half} some (vInt (c + 1)) ∗ R) $$ [Uu Uu2]
  · iunfold finallyI at Uu Uu2
    iunfold finallyI
    iapply untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ Uu Uu2
  imod finallyI_discharge (E := ⊤ \ ↑invN) (.thread i) G eventuallyN_subset hκu $$ Hc2 HK Kκu U
    [Hcu HR] with ⟨⟨Hcu, HR⟩, HK, #Dκu⟩
  · iframe
  imod Th.carriers_erase_discharged (⊤ \ ↑invN) i G κu $$ HG Dκu with HG
  have hdel : ∀ {t : Int} {κ : OblId}, get? (delete tickets (c + 1)) t = some κ → t ≠ c + 1 := by
    intro t κ h ht
    subst ht
    simp [Iris.Std.LawfulPartialMap.get?_delete_eq] at h
  imod Hclose $$ [Hnext Hcurr GMt GMa HMt HMa Hu1 Hcu HR] with -
  · inext
    iunfold lockInv
    iexists n, c + 1, tickets, acks
    iframe Hnext Hcurr GMt GMa
    isplitr
    · ipureintro
      exact hdom
    isplitr
    · ipureintro
      omega
    isplitr
    · ipureintro
      exact hdomt
    isplitl [HMt Hu1]
    · iapply (BigSepM.bigSepM_delete LUt).mpr
      isplitl [Hu1]
      · iapply (ticketEntry_iff _ _ _ _ _ _ _ _).mpr
        iframe Hu1
        ileft
        isplit
        · ipureintro
          omega
        · iexact Dκu
      · iapply BigSepM.bigSepM_mono (fun h => ticketEntry_serve _ _ _ _ _ (hdel h)) $$ HMt
    by_cases hcn1 : c + 1 = n
    · isplitl [HMa]
      · iapply BigSepM.bigSepM_impl $$ HMa
        imodintro
        iintro %t %a %hta Ht
        have := (hdomt t).mp ((hdom t).mpr (by simp [hta]))
        iapply ackEntry_serve _ hc.1 (by omega) $$ Ha Ht
      ileft
      isplit
      · ipureintro
        exact hcn1
      · iframe
    · obtain ⟨a, LUa⟩ := Option.isSome_iff_exists.mp
        ((hdom (c + 1 + 1)).mp ((hdomt (c + 1 + 1)).mpr (by omega)))
      icases (BigSepM.bigSepM_delete LUa).mp $$ HMa with ⟨Ha2, HMa⟩
      icases (ackEntry_iff _ _ _ _).mp $$ Ha2 with (⟨%ha, -⟩ | %ha | ⟨%ha, Ma2⟩)
      · exact absurd ha.2 (by omega)
      · exact absurd ha (by omega)
      isplitl [HMa]
      · iapply (BigSepM.bigSepM_delete LUa).mpr
        isplitr
        · iapply (ackEntry_iff _ _ _ _).mpr
          iright
          ileft
          ipureintro
          rfl
        · iapply BigSepM.bigSepM_impl $$ HMa
          imodintro
          iintro %t %a' %hta Ht
          have hne : t ≠ c + 1 + 1 := by
            intro ht
            subst ht
            simp [Iris.Std.LawfulPartialMap.get?_delete_eq] at hta
          iapply ackEntry_serve _ hc.1 hne $$ Ha Ht
      iright
      isplit
      · ipureintro
        omega
      · ileft
        iframe
  imodintro
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  iapply lwp_value'
  iapply HΦ
  iframe

end Specs

end Lantana.HeapLang.Examples.TicketLock2.Budgeted
