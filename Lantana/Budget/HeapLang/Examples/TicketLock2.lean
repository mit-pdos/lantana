/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2
public import Lantana.Budget.HeapLang.ProofMode

/-! # A starvation-free ticket lock, with units

The specifications of `Lantana.HeapLang.Examples.TicketLock2` with `Budget.unit` in place of a
measure: `init_spec`, `acquire_spec` with its spin loop `acquire_spin`, and `release_spec`.
`acquire` has its funds at a layer at or above `ℓ + ω` for a lock of the level `ℓ`, and runs the
spin as a call of `spinDepth` at the layer of its ticket, where the unlock obligation pays its
part; that obligation comes back with one unit of fuel at `ℓ`.  See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Iris.Std (get? insert delete)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depths of `init` and `release`: they call nothing. -/
abbrev initDepth : Depth := Depth.above []
abbrev releaseDepth : Depth := Depth.above []

/-- The depth of the spin loop of `acquire`, which waits and calls nothing. -/
abbrev spinDepth : Depth := Depth.above []

/-- The depth of `acquire`, which runs its spin loop as a call at the layer of its ticket. -/
abbrev acquireDepth : Depth := Depth.above [spinDepth]

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [TicketLock2G GF]
  [FairChoices Idx]

theorem init_spec (L : Layer) (lc : Fuel) (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗
          Budget.unit G L initDepth }}}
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
theorem acquire_spin (L : Layer) (i : ThreadId) (C : List ECtxItem) (G : OblIds)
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
      Budget.gas G L (Depth.inner []) ℵ -∗ (γ.γa ↪◯MAP[my + 1]{half} false) -∗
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

/-- Acquiring a lock of the level `ℓ` with funds above its tickets: the unlock obligation `κu` of
the ticket taken pays for its part of the spin at its own layer, and comes back with one unit of
fuel at `ℓ`. -/
theorem acquire_spec (L : Layer) (lc : Fuel) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) (h : ℓ +ₕ ω ≤ L) (R : IProp GF)
    (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L acquireDepth ∗ ownFairLockLevel γ ℓ dq ∗ isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ 1 ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HB, CF, #Hfl⟩ HΦ
  imod Budget.enter_keep (d := spinDepth) (by depth_lt) $$ HB with ⟨HS, HGas⟩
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
    ((Budget.Cost.call spinDepth).measure + 1 + 1)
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
  icases (Obl.fuel_add κu _ _ _).mp $$ Fκu with ⟨Fκu, Fκs⟩
  imod Budget.gas_part (L' := ℓ) (lt_tkLayer ℓ (t := n + 1) (by omega)) κu $$ Fκs HGas
    with ⟨HGas, HGκ⟩
  gas_step
  gas_step
  lwp_expr_simp
  gas_step
  have hL : tkLayer ℓ (n + 1) ≤ L :=
    Ordinals.Ordinal.le_of_lt (Ordinals.Ordinal.lt_of_lt_of_le (tkLayer_lt_omega ℓ (n + 1)) h)
  imod Budget.unit_mono (d' := spinDepth) hL (by depth_le) $$ HS with HS
  ihave Fκu := (Budget.paid_singleton κu (.call spinDepth)).2 $$ Fκu
  ihave Fκu := (Budget.paid_call spinDepth).1 $$ Fκu
  ihave HS := Budget.unit_insert κu G spinDepth $$ Fκu HS
  imod Budget.enter_wait $$ HS with HW
  imod Budget.gas_wait_ind κp (tkLayer_lt_tkLayer hℓ0 (by omega) (by omega))
    iprop((γ.γa ↪◯MAP[n + 1]{half} false) -∗
      threadExpr i C hl(v(&(spin curr n)) #()) -∗ thCarriers i (G.insert κu) -∗
      (threadExpr i C hl(#()) -∗ £ₒ lc -∗ thCarriers i (G.insert κu) -∗
        curr ↦{half} some (vInt n) -∗ R -∗ Φ hl_val(#())) -∗
      lWP hl(v(&(spin curr n)) #()) @ i {{ Φ }}) $$ HW Wp [] with HQ
  · imodintro
    iintro IH
    imodintro
    iintro HGas
    iapply acquire_spin (tkLayer ℓ (n + 1)) i C (G.insert κu) next curr γ R n κp κu
      (tkLayer ℓ0 n) lc Φ $$ Hinv Mtp Wp Mtu IH HGas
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
theorem release_spec (L : Layer) (lc : Fuel) (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) (κu : OblId) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G L releaseDepth ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken tl γ κu R ∗ R ∗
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
