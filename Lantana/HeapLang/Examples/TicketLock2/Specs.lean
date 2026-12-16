/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TicketLock2.Invariant

/-! # The starvation-free ticket lock: specifications

* `init_spec` (measure `4`): the cells, ticket `0` with a discharged obligation, and the lock,
  whose invariant is allocated later for any `R`.
* `acquire_spec` (measure `1` at the layer `ℓ + aleph`, lowered to `ℓ + ω`): `faa` takes the
  ticket `my` and allocates its unlock obligation `κu` at `ℓ + (my + 1)`; the spin loop
  (`acquire_spin`) is a witness induction on the previous holder's obligation, each unsuccessful
  pass giving `50` units of fuel at `ℓ + (my + 1)` to every child.
* `release_spec` (measure `100`): the store to `curr` discharges `κu` with `curr ↦ u + 1 ∗ R`.

See `Lantana/HeapLang/Examples/TicketLock2/Invariant.lean` for the invariant.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.TicketLock2

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Iris.Std (get? insert delete)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## Specifications -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TicketLock2G GF] [FairChoices Idx]

theorem init_spec : ∃ m : Measure, ∀ (ℓ : Layer) (i : ThreadId) (G : OblIds)
    (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&init) #()) ∗ thCarriers i G ∗ Obl.fuels G m }}}
        hl(v(&init) #()) @ i
      l{{{ (tl : Val) (γ : TicketLockName), RET tl; threadExpr i C hl(v(&tl)) ∗
        thCarriers i G ∗ ownFairLockLevel γ ℓ (.own 1) ∗
        (∀ (E : CoPset) (R : IProp GF) (r : GF.I) (_ : HasRank R r),
          R -∗ |={E}=>m isFairLock tl γ R) }}} := by
  refine ⟨4, fun ℓ i G C => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF⟩ HΦ
  unfold init
  lwp_pures
  -- `curr` first (right to left), then `next`.
  icases Obl.fuels_add 1 2 G $$ HF with ⟨HF1, HF⟩
  lwp_bind hl(ref(#0)) HT
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %curr ⟨HT, ⟨HG, -⟩, Hcurr, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  icases Obl.fuels_add 1 1 G $$ HF with ⟨HF1, HF⟩
  lwp_bind hl(ref(#0)) HT
  iapply lwp_alloc (G := G) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %next ⟨HT, ⟨HG, -⟩, Hnext, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_pures
  -- The ghost state: ticket `0`, served, with a discharged obligation.
  imod Obl.new_discharged ⊤ (tkLayer ℓ 0) with ⟨%κ, #Dκ, #Wκ⟩
  imod ghost_map_alloc_empty (K := Int) (V := OblId) (H := IntMap)
    with ⟨%γt, GMt⟩
  imod ghost_map_insert_persist 0 κ (Iris.Std.LawfulPartialMap.get?_empty _) $$ GMt
    with ⟨GMt, #Mt⟩
  imod ghost_map_alloc_empty (K := Int) (V := Bool) (H := IntMap) with ⟨%γa, GMa⟩
  imod ghost_map_insert_persist 0 true (Iris.Std.LawfulPartialMap.get?_empty _) $$ GMa
    with ⟨GMa, #Ma⟩
  imod lockLevel_alloc ℓ with ⟨%γc, CF⟩
  ihave #CFl := lockLevelLb_of_lockLevel γc _ ℓ $$ CF
  icases (pointsTo_halves curr _).mp $$ Hcurr with ⟨Hc1, Hc2⟩
  iapply lwp_value'
  iapply HΦ $$ %_ %⟨γt, γa, γc⟩
  iframe HT HG
  isplitl [CF]
  · unfold ownFairLockLevel
    iexact CF
  iintro %E %R %r %hR HR
  imod alwaysI_alloc (E := E) (N := invN) (P := lockInv γt γa γc next curr R)
    $$ [Hnext Hc1 Hc2 GMt GMa HR] with #HA
  · unfold lockInv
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

/-- The spin loop of `acquire` for the ticket `my`, by induction on the witness fuel of the
obligation `κp` of the ticket `my` (the unlock obligation of the previous holder): each
iteration in which `my` is not served observes `κp`, whose credit buys the fuel of the next
iteration. When `my` is served, the thread acknowledges its ticket `my + 1` and takes `R`. -/
theorem acquire_spin (i : ThreadId) (C : List ECtxItem) (G : OblIds) (next curr : Loc)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (my : Int) (κp κu : OblId)
    (ℓw : Layer) (F : OblMap (Layer × Measure))
    (hF : ([∗map] f ↦ lm ∈ F, (Obl.fuel f lm.1 lm.2 : IProp GF)) ⊢ Obl.fuels G 4)
    (Φ : Val → IProp GF) (α : Fuel) :
    alwaysI invN (lockInv γ.γt γ.γa γ.γc next curr R) ⊢
      (γ.γt ↪◯MAP[my]{.discard} κp) -∗ Wit.layer κp ℓw -∗
      (γ.γt ↪◯MAP[my + 1]{.discard} κu) -∗ (γ.γa ↪◯MAP[my + 1]{half} false) -∗
      Wit.fuels κp ℓw α F -∗
      threadExpr i C hl(v(&(spin curr my)) #()) -∗ thCarriers i G -∗ Obl.fuels G 4 -∗
      (threadExpr i C hl(#()) -∗ thCarriers i G -∗ curr ↦{half} some (vInt my) -∗ R -∗
        Φ hl_val(#())) -∗
      lWP hl(v(&(spin curr my)) #()) @ i {{ Φ }} := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
  iintro #Hinv #Mtp #Wp #Mtu Ma WF HT HG HF HΦ
  lwp_pures
  -- The load of `curr`, in the invariant; it observes `κp`.
  lwp_bind hl(!#curr) HT
  ihave Hacc := alwaysI_acc (E := ⊤) (N := invN) (P := lockInv γ.γt γ.γa γ.γc next curr R)
    (fun _ _ => CoPset.mem_full) $$ Hinv
  ihave Hacc := fupd_mupd _ _ _ $$ Hacc
  imod Hacc with ⟨Hi, Hclose⟩
  iunfold lockInv at Hi
  icases Hi with ⟨%n, %c, %tickets, %acks, Hnext, Hcurr, ⟨GMt, GMa⟩, %hdom, %hc, %hdomt, HMt,
    HMa, Hlast⟩
  icases Obl.fuels_add 1 2 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (C := _ ++ C) (G := G) (R := {κp}) $$ [HT HG HF1 Hcurr]
  · iframe HT Hcurr
    iapply stepPre_wit $$ HG HF1 Wp
  iintro ⟨HT, ⟨HG, HW⟩, Hcurr⟩
  ihave %LUa := ghost_map_lookup $$ GMa Ma
  by_cases hmy : c = my
  · -- My turn: acknowledge the ticket `my + 1` and take `R`.
    subst hmy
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
    · iunfold lockInv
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
    lwp_pures
    simp only [beq_self_eq_true]
    lwp_pures
    iapply lwp_value'
    iapply HΦ $$ HT HG Hcurr2 HR
  · -- Not my turn: `κp` is not discharged, and its credit pays the next iteration.
    icases Wit.creds_singleton κp $$ HW with (Hcr | #Hd)
    rotate_left
    · iexfalso
      ihave %LUp := ghost_map_lookup $$ GMt Mtp
      icases (BigSepM.bigSepM_delete LUp).mp $$ HMt with ⟨Hp, -⟩
      icases (ticketEntry_iff _ _ _ _ _ _ _ _).mp $$ Hp with ⟨-, (⟨%hp, -⟩ | ⟨%hp, Hu⟩)⟩
      · -- `my` has been served before: its successor `my + 1` would be acknowledged.
        icases (BigSepM.bigSepM_delete LUa).mp $$ HMa with ⟨Ha, -⟩
        icases (ackEntry_iff _ _ _ _).mp $$ Ha with (⟨%ha, #Ht⟩ | %ha | ⟨%ha, -⟩)
        · ihave %h := ghost_map_elem_agree $$ [Ma Ht]
          · iframe Ma
            iexact Ht
          simp at h
        · exact absurd ha (by omega)
        · exact absurd ha.1 (by omega)
      · iapply finallyI_discharged_false $$ Hu Hd
    imod Hclose $$ [Hnext Hcurr GMt GMa HMt HMa Hlast] with -
    · iunfold lockInv
      iexists n, c, tickets, acks
      iframe Hnext Hcurr GMt GMa HMt HMa Hlast
      ipureintro
      exact ⟨hdom, hc, hdomt⟩
    imodintro
    ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
    lwp_expr_simp
    imod Wit.fuels_decr κp ℓw α F $$ WF Hcr with ⟨%α₀, %hlt, WF, Fs⟩
    ihave HF' := hF $$ Fs
    lwp_step HT HG HF
    rw [show (vInt c == vInt my) = false by simp [hmy]]
    lwp_step HT HG HF
    iapply IH α₀ hlt $$ Hinv Mtp Wp Mtu Ma WF HT HG HF' HΦ

/-- Acquiring: the thread takes the ticket `my` and spins until it is served. Its unlock
obligation `κu`, a new child at the layer `ℓ + (my + 1)` registered at the ticket `my + 1`,
pays for the spinning together with the fuel of the other children (lowered from `ℓ + ℵ` to
`ℓ + ω`), and comes back with fuel `μ` at the level `ℓ` for the critical section. -/
theorem acquire_spec : ∃ m : Measure, ∀ (μ : Measure) (i : ThreadId) (G : OblIds)
    (tl : Val) (γ : TicketLockName) (dq : DFrac) (ℓ : Layer) (R : IProp GF) {r : GF.I}
    [HasRank R r] (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&acquire) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g (ℓ +ₕ aleph) m) ∗ ownFairLockLevel γ ℓ dq ∗
          isFairLock tl γ R }}}
        hl(v(&acquire) v(&tl)) @ i
      l{{{ (κu : OblId), RET hl_val(#()); threadExpr i C hl(#()) ∗ ⌜κu ∉ G⌝ ∗
        thKids i (G.insert κu) ∗ thCarriers i (G.insert κu) ∗ oblKids κu ∅ ∗
        Obl.fuel κu ℓ μ ∗ ownFairLockLevel γ ℓ dq ∗ lockToken tl γ κu R ∗ R }}} := by
  refine ⟨1, ?_⟩
  intro μ i G tl γ dq ℓ R r _ C
  iintro %Φ !> ⟨HT, HK, HG, HF, CF, #Hfl⟩ HΦ
  -- The fuel of the children, at the layer `ℓ + ω`: `100` for the steps, `1` for the loop.
  imod Obl.fuel_extend_set G (omega_lt_aleph ℓ) ((100 : Measure) + 1) $$ HF with HF
  icases (Obl.fuel_add_set G _ _ _).mp $$ HF with ⟨HF, HFw⟩
  ihave HF := Obl.fuels_init G 100 _ $$ HF
  unfold isFairLock
  icases Hfl with ⟨%next, %curr, %htl, #Hinv⟩
  subst htl
  unfold acquire
  lwp_pures
  -- The ticket: `faa` on `next`, in the invariant; the unlock obligation follows the step.
  lwp_bind hl(faa(#next, #1)) HT
  icases Obl.fuels_add 1 92 G $$ HF with ⟨HF1, HF⟩
  ihave Hacc := alwaysI_acc (E := ⊤) (N := invN) (P := lockInv γ.γt γ.γa γ.γc next curr R)
    (fun _ _ => CoPset.mem_full) $$ Hinv
  ihave Hacc := fupd_mupd _ _ _ $$ Hacc
  imod Hacc with ⟨Hi, Hclose⟩
  iunfold lockInv at Hi
  icases Hi with ⟨%n, %c, %tickets, %acks, Hnext, Hcurr, ⟨GMt, GMa⟩, %hdom, %hc, %hdomt, HMt,
    HMa, Hlast⟩
  iapply lwp_faa (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hnext]
  · iframe HT Hnext
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Hnext⟩
  -- The obligation `κp` of the ticket `n`, which this thread waits for.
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
  icases lockLevel_get_lockLevelLb _ _ _ $$ CF with ⟨CF, #CFl⟩
  -- The unlock obligation `κu` of the ticket `n + 1`.
  imod untilI_alloc (E := ⊤ \ ↑invN) (.thread i) G G (tkLayer ℓ (n + 1))
    (((50 : Measure) + 50 * ▽) + 1) $$ [] HK HG with ⟨%κu, %hκu, HK, HG, Kκu, Fκu, #Wκu, A⟩
  · iapply Par.le_thread
  imod A $$ %(⊤ \ ↑invN) %eventuallyN %iprop(True) %iprop(curr ↦{half} some (vInt (n + 1)) ∗ R)
    %_ %_ %_ %inferInstance %inferInstance %inferInstance [] with U
  · ipureintro
    trivial
  icases untilI_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half) (Qp.half_add_half 1).symm
    $$ U with ⟨U1, U2⟩
  icases (Obl.fuel_add κu _ _ _).mp $$ Fκu with ⟨Fκu, Qκu⟩
  imod Obl.fuel_extend κu (lt_tkLayer ℓ (t := n + 1) (by omega)) μ $$ Qκu with Qκu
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
  · iunfold lockInv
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
    · -- The lock was free: the new ticket is the next one.
      isplitl [HMa]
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
  -- The fuel of the steps: `50` from the old children and from `κu`.
  icases (Obl.fuel_add κu _ _ _).mp $$ Fκu with ⟨Fκu, Fκw⟩
  icases Obl.fuels_add 42 50 G $$ HF with ⟨-, HF⟩
  ihave HF := Obl.fuels_insert G κu _ _ $$ Fκu HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_step HT HG HF
  -- The witness induction on `κp` (at `ℓ0 + n < ℓ + (n + 1)`): `50` per credit for the children.
  imod Obl.fuel_extend_set G (tkLayer_lt_omega ℓ (n + 1)) (50 * ▽) $$ HFw with HFw
  ihave HFw := (OblIds.bigSepS_insert hκu).mpr $$ [HFw Fκw]
  · iframe
  icases Wit.fuels_init κp (tkLayer ℓ0 n) $$ Wp with ⟨%α, WF⟩
  imod Wit.fuels_add_map κp (tkLayer ℓ0 n) α ∅ (G.insert κu) (tkLayer ℓ (n + 1)) 50
    (tkLayer_lt_tkLayer hℓ0 (by omega) (by omega)) $$ WF HFw with WF
  have hF : ([∗map] f ↦ lm ∈ ((∅ : OblMap (Layer × Measure)) ∪
      (Iris.Std.FiniteMap.ofSet (tkLayer ℓ (n + 1), (50 : Measure)) (G.insert κu) :
        OblMap (Layer × Measure))), Obl.fuel f lm.1 lm.2) ⊢@{IProp GF}
      Obl.fuels (G.insert κu) 4 := by
    rw [OblMap.empty_union]
    refine (BigSepM.bigSepM_ofSet
      (fun f (lm : Layer × Measure) => Obl.fuel f lm.1 lm.2) (G.insert κu)
      _).1.trans ?_
    refine (Obl.fuels_init _ 50 _).trans ?_
    exact (Obl.fuels_add 4 46 _).trans sep_elim_left
  icases Obl.fuels_add 4 43 _ $$ HF with ⟨HF, -⟩
  iapply acquire_spin i C (G.insert κu) next curr γ R n κp κu (tkLayer ℓ0 n) _ hF Φ α
    $$ Hinv Mtp Wp Mtu Ma1 WF HT HG HF [HΦ HK Kκu Qκu CF U1]
  iintro HT HG Hcurr2 HR
  iapply HΦ $$ %κu
  iframe HT HK HG Kκu Qκu CF HR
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
next ticket: its unlock obligation `κu` is discharged with `curr ↦ u + 1` and `R`, and the
next ticket's thread, if any, finds the lock free with its acknowledgement pending. -/
theorem release_spec : ∃ m : Measure, ∀ (i : ThreadId) (G : OblIds) (tl : Val)
    (γ : TicketLockName) (R : IProp GF) {r : GF.I} [HasRank R r] (κu : OblId)
    (C : List ECtxItem),
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&release) v(&tl)) ∗ thKids i G ∗ thCarriers i G ∗
          Obl.fuels G m ∗ ⌜κu ∈ G⌝ ∗ oblKids κu ∅ ∗ lockToken tl γ κu R ∗ R ∗
          isFairLock tl γ R }}}
        hl(v(&release) v(&tl)) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ thKids i (G.erase κu) ∗
        thCarriers i (G.erase κu) }}} := by
  refine ⟨100, ?_⟩
  intro i G tl γ R r _ κu C
  iintro %Φ !> ⟨HT, HK, HG, HF, %hκu, Kκu, Htok, HR, #Hfl⟩ HΦ
  unfold lockToken
  icases Htok with ⟨%next, %curr, %u, %htl, Hcu, #Mtu, Uu⟩
  subst htl
  unfold isFairLock
  icases Hfl with ⟨%next', %curr', %htl', #Hinv⟩
  obtain ⟨rfl, rfl⟩ : next = next' ∧ curr = curr' := by
    simpa only [Val.pair.injEq, Val.lit.injEq, BaseLit.loc.injEq] using htl'
  unfold release
  lwp_pures
  -- The load of `curr`, with the holder's half.
  lwp_bind hl(!#curr) HT
  icases Obl.fuels_add 1 95 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_load (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hcu]
  · iframe HT Hcu
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Hcu⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_pures
  -- The store, in the invariant; the discharge of `κu` follows the step.
  lwp_bind hl(#curr ← v(&(vInt (u + 1)))) HT
  icases Obl.fuels_add 1 93 G $$ HF with ⟨HF1, -⟩
  ihave Hacc := alwaysI_acc (E := ⊤) (N := invN) (P := lockInv γ.γt γ.γa γ.γc next curr R)
    (fun _ _ => CoPset.mem_full) $$ Hinv
  ihave Hacc := fupd_mupd _ _ _ $$ Hacc
  imod Hacc with ⟨Hi, Hclose⟩
  iunfold lockInv at Hi
  icases Hi with ⟨%n, %c, %tickets, %acks, Hnext, Hcurr, ⟨GMt, GMa⟩, %hdom, %hc, %hdomt, HMt,
    HMa, Hlast⟩
  icombine Hcurr Hcu gives %hcu
  obtain rfl : c = u := by simpa using hcu.2
  ihave Hfull := (pointsTo_halves curr _).mpr $$ [Hcurr Hcu]
  · iframe
  iapply lwp_store (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hfull]
  · iframe HT Hfull
    iapply stepPre_nil $$ HG HF1
  iintro ⟨HT, ⟨HG, -⟩, Hfull⟩
  icases (pointsTo_halves curr _).mp $$ Hfull with ⟨Hcurr, Hcu⟩
  -- The ticket `c + 1` is the holder's: its obligation `κu` is pending.
  ihave %LUt := ghost_map_lookup $$ GMt Mtu
  icases (BigSepM.bigSepM_delete LUt).mp $$ HMt with ⟨Hu, HMt⟩
  icases (ticketEntry_iff _ _ _ _ _ _ _ _).mp $$ Hu with ⟨Hu1, (⟨%hu, -⟩ | ⟨%hu, Uu2⟩)⟩
  · exact absurd hu.2 (by omega)
  -- The lock is taken: the acknowledgement of `c + 1` is there.
  icases Hlast with (⟨%hcn, -⟩ | ⟨%hcn, (⟨-, Hcurr', -⟩ | #Ha)⟩)
  · exact absurd hcn (by omega)
  · iexfalso
    icombine Hcurr Hcurr' gives %h
    simp only [Option.some.injEq, Val.lit.injEq, BaseLit.int.injEq] at h
    exact absurd h.2 (by omega)
  ihave U : finallyI eventuallyN κu 1 iprop(curr ↦{half} some (vInt (c + 1)) ∗ R) $$ [Uu Uu2]
  · iapply finallyI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ Uu Uu2
  imod finallyI_discharge (E := ⊤ \ ↑invN) (.thread i) G eventuallyN_subset hκu $$ HK Kκu U
    [Hcu HR] with ⟨⟨Hcu, HR⟩, HK, #Dκu⟩
  · iframe
  imod Th.carriers_erase_discharged (⊤ \ ↑invN) i G κu $$ HG Dκu with HG
  have hdel : ∀ {t : Int} {κ : OblId}, get? (delete tickets (c + 1)) t = some κ → t ≠ c + 1 := by
    intro t κ h ht
    subst ht
    simp [Iris.Std.LawfulPartialMap.get?_delete_eq] at h
  imod Hclose $$ [Hnext Hcurr GMt GMa HMt HMa Hu1 Hcu HR] with -
  · iunfold lockInv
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
    · -- No ticket is pending: the lock is free.
      isplitl [HMa]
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
    · -- The next ticket `c + 2` is pending: the lock is free for it.
      obtain ⟨a, LUa⟩ := Option.isSome_iff_exists.mp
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

end Lantana.HeapLang.Examples.TicketLock2
