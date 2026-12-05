/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.HandoffFlagStableClient
public import Lantana.Budget.HeapLang.Examples.FlagStable
public import Lantana.Budget.HeapLang.Examples.HandoffClient

/-! # A client of the handoff over the stable flag, with units

The main thread of `Lantana.HeapLang.Examples.HandoffFlagStableClient` against
`FlagStable.Budgeted` and `Handoff.Budgeted`.  The code is `HandoffClient`'s, so the depth and the
layer of the commitments are `HandoffClient.Budgeted`'s, and the proof of `main_spec` is its proof,
with the three wait levels `u < v < w`.  `mainRes` and `main_pre` name no measure.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (v1)
open Lantana.HeapLang.Examples.FlagStable (flagTk isFlag isFlagTr flagTrSpec)
open Lantana.HeapLang.Examples.Handoff (HandoffG HandoffName handoffInvTrSpec vNone)
open Lantana.HeapLang.Examples.Handoff.Budgeted (isHandoff isTask taskAt)
open Lantana.HeapLang.Examples.HandoffClient (main returnN flagN mainPost rHandoff tp0 σ0)
open Lantana.HeapLang.Examples.HandoffClient.Budgeted (mainDepth mainLayer)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

section Spec
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [FairChoices Idx]

/-- The main thread, called at the wait level `w`, with the handoff of the level `u` and the
flag of the level `v`.  Besides returning, it commits to creating a flag and a handoff cell. -/
theorem main_spec (u v w : WaitLevel) (h₁ : u < v) (h₂ : v < w) (i : ThreadId) (kl kc : OblId) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kl, kc} ∗
          thCarriers i {kl, kc} ∗ Budget.unit {kl, kc} w mainDepth ∗ ⌜kl ≠ kc⌝ ∗
          oblKids kl ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kl 1 (exits v1 @ i) ∗
          finallyI flagN kc 1 iprop((∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
            (∃ (b : Loc) (γ : HandoffName) (v : WaitLevel) (d : Depth), isHandoff b γ v d)) }}}
        hl(v(&main) #()) @ i
      l{{{ (r : Val), RET r; threadExpr i [] hl(&r) ∗
        lwp.liftTerm i (fun _ v => iprop(⌜v = v1⌝)) r }}} := by
  have huv : u.oblLayer < v.oblLayer := Ordinals.Ordinal.lt_trans
    (WaitLevel.oblLayer_lt_fundLayer h₁) (WaitLevel.fundLayer_lt_oblLayer Ordinals.Ordinal.le_rfl)
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hkl, Hkc, HFl, HFc⟩ HΦ
  imod Budget.enter_keep (d := Flag.Budgeted.waitDepth) (by depth_lt) $$ HB with ⟨HW, HGas⟩
  imod Budget.gas_waitLevel_mono
    (Ordinals.Ordinal.le_of_lt (Ordinals.Ordinal.lt_trans h₁ h₂)) _ _ $$ HGas with HGas
  unfold main
  gas_step with Hlc : 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hc1, Hc2⟩
  lwp_expr_simp
  gas_step
  lwp_bind hl(allocn(#1, v(none()))) HT
  gas_fuel HF1
  iapply lwp_alloc (o := 0) (C := _) (G := {kl, kc}) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %b ⟨HT, ⟨-, HG, -⟩, Hb, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  imod Obl.new ⊤ (.thread i) {kl, kc} {kl, kc} u.oblLayer 1
    $$ [] HK HG with ⟨%gj, %hgj, HK, HG, Kgj, Agj, Fgj, #Wgj⟩
  · iapply Par.le_thread
  rw [show (hl_val(none()) : Val) = vNone from rfl]
  icases (pointsTo_halves b _).mp $$ Hb with ⟨Hb, Hb0⟩
  imod Handoff.Budgeted.isHandoff_initialize ⊤ b u Flag.Budgeted.setDepth gj $$ Hb0 Kgj Wgj
    with ⟨%γ, #Hh, Gv⟩
  imod Budget.gas_insert (WaitLevel.fundLayer_lt_oblLayer Ordinals.Ordinal.le_rfl) gj _ _
    $$ Fgj HGas with HGas
  lwp_bind hl(fork(v(&Handoff.receive) #b)) HT
  have hsub : ({gj} : OblIds) ⊆ ({kl, kc} : OblIds).insert gj := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  gas_unit HU
  imod Budget.unit_fork hsub (d' := Handoff.Budgeted.receiveDepth Flag.Budgeted.setDepth)
    (by depth_lt) $$ HU with ⟨HF, Hmv, HUj⟩
  iapply lwp_fork (o := 0) (G := ({kl, kc} : OblIds).insert gj) (R := ∅) {gj}
    iprop(Obl.assigned gj 1 ∗
      Budget.unit {gj} u (Handoff.Budgeted.receiveDepth Flag.Budgeted.setDepth) ∗
      (γ.γd ↪VAR{.own (1 : Qp).half} gj))
    hl(v(&Handoff.receive) #b) hsub $$ [] [HT HK HG HF Hmv Agj HUj Gv]
  · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Agj, HUj, Gv⟩ HΦ'
    iapply lwp_mupd
    iapply Handoff.Budgeted.receive_spec u 0 j b gj γ u Flag.Budgeted.setDepth
      Ordinals.Ordinal.le_rfl [] $$ [HTj HKj HGj HUj Agj Gv]
    · iframe HTj HKj HGj HUj Agj Gv
      iexact Hh
    iintro %r ⟨-, -, HKj, -⟩
    imod Th.terminate ⊤ j $$ HAj HKj with #Hd
    imodintro
    iapply HΦ'
    unfold lwp.liftTerm
    isplitl
    · iexact Hd
    · ipureintro
      trivial
  · iframe HT HK Agj HUj Gv Hmv
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨-, HG, -⟩, HK⟩
  have hdiff : ∀ z, z ∈ ({kl, kc} : OblIds).insert gj \ {gj} ↔ z ∈ ({kl, kc} : OblIds) := by
    intro z
    simp at hgj ⊢
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HGas := Budget.gas_subset _ _ (B := {kl, kc}) (fun z hz => by simp at hz ⊢; grind)
    $$ HGas
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  imod Obl.new ⊤ (.thread i) {kl, kc} {kl, kc} v.oblLayer 1
    $$ [] HK HG with ⟨%g0, %hg0, HK, HG, Kg0, Ag0, Fg0, #Wg0⟩
  · iapply Par.le_thread
  imod Budget.gas_insert (WaitLevel.fundLayer_lt_oblLayer (Ordinals.Ordinal.le_of_lt h₁)) g0 _ _
    $$ Fg0 HGas with HGas
  gas_unit HB : Flag.Budgeted.initDepth
  iapply FlagStable.Budgeted.init_spec u 0 i (({kl, kc} : OblIds).insert g0) (.obl g0) ∅ ∅
    v.oblLayer _ $$ [HT HG HB Kg0]
  · iframe HT HG HB Kg0
    iapply Par.le_obl (ℓq := v.oblLayer) g0 (Ordinals.Ordinal.le_refl _) $$ Wg0
  iintro %x %k ⟨HT, -, HG, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  ihave Hc1 := tlc_one_nat.mpr $$ Hc1
  imod finallyI_discharge (E := ⊤) (.thread i) (({kl, kc} : OblIds).insert g0)
    (fun _ _ => CoPset.mem_full) (by simp) $$ Hc1 HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · isplitl
    · iexists x, k, v.oblLayer
      iexact Hflag
    · iexists b, γ, u, Flag.Budgeted.setDepth
      iexact Hh
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ (({kl, kc} : OblIds).insert g0).erase kc ↔ z ∈ ({kl} : OblIds).insert g0 := by
    intro z
    simp at hg0 ⊢
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HGas := Budget.gas_subset _ _ (B := ({kl} : OblIds).insert g0)
    (fun z hz => by simp at hz ⊢; grind) $$ HGas
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Handoff.send) #b v(&Flag.set) #x) HT
  have hg0' : g0 ∉ ({kl} : OblIds) := fun h => hg0 (by simp at h ⊢; simp [h])
  gas_unit HB : Handoff.Budgeted.sendDepth
  iapply Handoff.Budgeted.send_spec u 0 i b Flag.set hl_val(#x) (({kl} : OblIds).insert g0)
    (.obl g0) {k} {k} γ u Flag.Budgeted.setDepth v.oblLayer huv _
    $$ [HT HG HB Kg0 Fk Hb Htk Hkk]
  · iframe HT HG HB Hb
    isplitl [Kg0]
    · iapply Par.kids_congr _ $$ Kg0
      intro z
      simp
    isplitr
    · ipureintro
      exact fun _ h => h
    isplitl [Fk]
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact Fk
    isplitl
    · unfold isTask
      iexists iprop(flagTk x k ∗ oblKids k ∅)
      iframe Htk Hkk
      unfold taskAt
      iintro %lc' %i' %G' %p' %K'' %C' %Φ'' !>
        ⟨HT', HKi', HG', HB', HK', %hK', Htk', Hkk'⟩ HΦ''
      iapply FlagStable.Budgeted.set_spec u lc' i' x G' p' K'' k v.oblLayer C'
        $$ [HT' HG' HB' HK' Hkk' Htk']
      · iframe
        isplitl
        · ipureintro
          exact hK' _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
        · iexact Hflag
      iintro ⟨HT', Hlc', HG', HK', -⟩
      iapply HΦ''
      iframe
      iapply Par.kids_congr _ $$ HK'
      intro z
      simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_diff_iff,
        Iris.Std.LawfulSet.mem_singleton]
      grind
    · iexact Hh
  iintro ⟨HT, -, HG, Kg0⟩
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 Std.ExtTreeSet.mem_insert_self $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HG D0 with HG
  have hg0e : ∀ z, z ∈ (({kl} : OblIds).insert g0).erase g0 ↔ z ∈ ({kl} : OblIds) := by
    intro z
    simp at hg0' ⊢
    grind
  ihave HG := Th.carriers_congr hg0e $$ HG
  ihave HK := Par.kids_congr hg0e $$ HK
  ihave HGas := Budget.gas_subset _ _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HGas
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold Handoff.vUnit
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #x) HT
  ihave HW := Budget.unit_subset _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HW
  iapply FlagStable.Budgeted.wait_spec w 0 i x {kl} k v.oblLayer
    (WaitLevel.oblLayer_lt_fundLayer h₂) _ $$ [HT HG HW]
  · iframe HT HG HW
    iexact Hflag
  iintro ⟨HT, -, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  gas_step
  gas_step
  lwp_expr_simp
  rw [show (hl(#1) : Exp) = .val hl_val(#1) from rfl]
  iapply lwp_value_mupd'.mpr
  ihave Hc2 := tlc_one_nat.mpr $$ Hc2
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT Hc2 HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    rfl

/-- What the main thread `i` commits to: a flag and a handoff exist. -/
abbrev flagAndHandoff : IProp GF :=
  iprop((∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
    (∃ (b : Loc) (γ : HandoffName) (v : WaitLevel) (d : Depth), isHandoff b γ v d))

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) : IProp GF :=
  iprop(∃ kl kc : OblId, finallyI returnN kl 1 (exits v1 @ i) ∗ finallyI flagN kc 1 flagAndHandoff ∗
    (thActive i ∗ thKids i {kl, kc} ∗ thCarriers i {kl, kc} ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗
      ⌜kl ≠ kc⌝ ∗ Budget.seed {kl, kc} 2))

/-- From the main thread's token, its running handle, and its empty node and bill: its
commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) :
    threadExpr (GF := GF) i [] hl(v(&main) #()) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m mainRes i ∗
        (mainRes i -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  iintro HT HA HK HG
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ mainLayer 1 $$ [] HK HG with
    ⟨%kl, -, HK, HG, Hkl, Fkl, -, Akl⟩
  · iapply Par.le_thread
  imod Akl $$ %⊤ %returnN %iprop(True) %(exits v1 @ i) [] with Ul
  · inext
    ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ mainLayer 1 $$ [] HK HG with
    ⟨%kc, %hkc, HK, HG, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %flagN %iprop(True) %(flagAndHandoff (GF := GF)) [] with Uc
  · inext
    ipureintro
    trivial
  have hne : kl ≠ kc := by
    rintro rfl
    exact hkc Std.ExtTreeSet.mem_insert_self
  imodintro
  have hpair : ∀ z, z ∈ (((∅ : OblIds).insert kl).insert kc) ↔ z ∈ ({kl, kc} : OblIds) := by
    intro z
    simp
    grind
  isplitl [Ul Uc HA HK HG Hkl Hkc Fkl Fkc]
  · unfold mainRes finallyI
    iexists kl, kc
    iframe Ul Uc HA Hkl Hkc
    isplitl [HK]
    · iapply Par.kids_congr hpair $$ HK
    isplitl [HG]
    · iapply Th.carriers_congr hpair $$ HG
    isplitr
    · ipureintro
      exact hne
    unfold Budget.seed
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kl, %kc, HFl, HFc, HA, HK, HG, Hkl, Hkc, %hne, HF⟩
  imod Budget.seed_unit (w := 2) Ordinals.Ordinal.le_rfl mainDepth $$ HF with HF
  imodintro
  iapply main_spec 0 1 2 Ordinals.Ordinal.zero_lt_one
    (Ordinals.Ordinal.ofNat_lt_ofNat_iff.mpr (by decide)) i kl kc
    $$ [HT HA HK HG HF Hkl Hkc HFl HFc]
  · iframe
    ipureintro
    exact hne
  iintro %r ⟨-, Hd⟩
  iexact Hd

end Spec

/-! ## The guarantee -/

section Guarantee
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [HandoffG GF]
  [FairChoices Idx]

/-- Inferred, with the guarantees of the flag and of the handoff as instances: the flag's
location and the handoff's cell are trace-visible, the names, levels and depths ghost. -/
theorem guar_mainRes (i : ThreadId) : ⊢@{IProp GF} mainRes i ⊨ₜ gMain i := by
  unfold mainRes gMain
  exact IntoGuar.into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag
gets created that is `0` until it is `1` forever (or `1` forever), and a handoff cell gets
created that from then on always holds `NONE` or a task. -/
theorem handoffClient_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rHandoff τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 (gMain 0) (rMain 0 ∧ₜ rHandoff)
    (gMain_external_subset 0) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro Hc HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HG⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HK HG with ⟨HP, Hwp⟩
  imodintro
  iexists mainRes 0
  isplitr
  · iapply guar_mainRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- The stronger flag property: some flag gets created that, once it is `1`, stays `1`. -/
theorem handoffClient_flag_stays (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (◇ₜ (∃ₜ x : Loc, FlagStable.flagStaysTr x)) τ := by
  obtain ⟨⟨_, m, hm, ⟨x, hx⟩, hbef⟩, _⟩ := handoffClient_adequacy τ hbeh hfair hpos hinit
  exact ⟨m, hm, ⟨x, FlagStable.isFlagTr_stays x _ hx⟩, hbef⟩

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `1`. -/
theorem handoffClient_safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _
  refine ⟨2, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro Hc HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HG⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HK HG with ⟨HP, Hwp⟩
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Liveness and safety together, over the same fair behaviors. -/
theorem handoffClient_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rHandoff τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨handoffClient_adequacy τ hbeh hfair hpos hinit,
    handoffClient_safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted
