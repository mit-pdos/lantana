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
with the handoff at a layer `ℓh`, the flag at a layer `ℓf` and the funds at a layer `L`; the task,
which registers the invariant of the set flag, is stored as the floor of its judgment at the rank
`taskRank` of the plain file (`isTask_set`).
`mainRes` and `main_pre` name no measure.  See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.HandoffFlagStableClient.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (v1)
open Lantana.HeapLang.Examples.FlagStable (flagTk isFlag)
open Lantana.HeapLang.Examples.Handoff (HandoffG HandoffName vNone)
open Lantana.HeapLang.Examples.Handoff.Budgeted (isHandoff isTask taskAt)
open Lantana.HeapLang.Examples.HandoffClient (main returnN flagN mainPost rHandoff tp0 σ0)
open Lantana.HeapLang.Examples.HandoffClient.Budgeted (mainDepth mainLayer)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The task -/

section Task
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The task `set x` at layer `0`, stored as the floor at `taskRank` of its judgment, which is
`FlagStable.Budgeted.set_spec` (which registers the invariant of the set flag) at the ambient
domain and temporal layer: with the flag's token, the flag and its obligation `k` without
children, a task of the depth of `set` below any layer `ℓ > 0` that discharges `k`. -/
theorem isTask_set [InDomain GF Rank.zero] [InDomain GF (Rank.succ Rank.zero)]
    [InDomain GF (Rank.succ (Rank.succ Rank.zero))] (x : Loc) (k : OblId) (ℓf ℓ : Layer)
    (h : 0 < ℓ) :
    ⊢@{IProp GF} flagTk x k -∗ oblKids k ∅ -∗ isFlag x k ℓf -∗
      isTask (taskRank GF) ℓ Flag.Budgeted.setDepth Flag.set hl_val(#x) {k} := by
  have hfs := FlagStable.Budgeted.set_spec (GF := GF)
  iintro Htk Hkk #Hflag
  unfold isTask
  iexists 0
  isplit
  · ipureintro
    exact h
  imodintro
  unfold taskAt
  iintro %i' %G' %p' %K'' %C' ⟨HT', HKi', HG', HB', HK', %hK'⟩
  iapply hfs 0 i' x G' p' K'' k ℓf C' $$ [HT' HG' HB' HK' Hkk Htk]
  · iframe
    isplitl
    · ipureintro
      exact hK' _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
    · iexact Hflag
  iintro ⟨HT', HG', HK', -⟩
  iframe
  iapply Par.kids_congr _ $$ HK'
  intro z
  simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_diff_iff,
    Iris.Std.LawfulSet.mem_singleton]
  grind

end Task

/-! ## The specification -/

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [HandoffG GF] [FairChoices Idx] [FullDomain GF]

/-- The main thread, with funds of the layer `L`, the handoff at a layer `ℓh` and the flag at a
layer `ℓf` between them.  Besides returning, it commits to creating a flag and a handoff cell. -/
theorem main_spec (ℓh ℓf L : Layer) (h₀ : 0 < ℓh) (h₁ : ℓh < ℓf) (h₂ : ℓf < L) (i : ThreadId)
    (kl kc : OblId) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kl, kc} ∗
          thCarriers i {kl, kc} ∗ Budget.unit {kl, kc} L mainDepth ∗ ⌜kl ≠ kc⌝ ∗
          oblKids kl ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kl 1 (exits v1 @ i) ∗
          finallyI flagN kc 1 iprop((∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
            (∃ (b : Loc) (γ : HandoffName) (ℓ : Layer) (d : Depth),
              isHandoff (taskRank GF) b γ ℓ d)) }}}
        hl(v(&main) #()) @ i
      l{{{ (r : Val), RET r; threadExpr i [] hl(&r) ∗
        lwp.liftTerm i (fun _ v => iprop(⌜v = v1⌝)) r }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hkl, Hkc, HFl, HFc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_step
  lwp_expr_simp
  gas_step
  lwp_bind hl(allocn(#1, v(none()))) HT
  gas_fuel HF1
  iapply lwp_alloc (C := _) (G := {kl, kc}) (R := ∅) $$ [HT HG HF1]
  · iframe HT
    iapply stepPre_nil $$ HG HF1
  iintro %b ⟨HT, ⟨HG, -⟩, Hb, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  imod Obl.new ⊤ (.thread i) {kl, kc} {kl, kc} ℓh 1
    $$ [] HK HG with ⟨%gj, %hgj, HK, HG, Kgj, Agj, Fgj, #Wgj⟩
  · iapply Par.le_thread
  rw [show (hl_val(none()) : Val) = vNone from rfl]
  icases (pointsTo_halves b _).mp $$ Hb with ⟨Hb, Hb0⟩
  imod Handoff.Budgeted.isHandoff_initialize (taskRank GF) ⊤ b ℓh Flag.Budgeted.setDepth gj
    $$ Hb0 Kgj Wgj with ⟨%γ, #Hh, Gv⟩
  imod Budget.gas_part (L' := 0) h₀ gj $$ Fgj HGas with ⟨HGas, HGj⟩
  lwp_bind hl(fork(v(&Handoff.receive) #b)) HT
  have hsub : ({gj} : OblIds) ⊆ ({kl, kc} : OblIds).insert gj := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  gas_unit HU at 0
  imod Budget.unit_fork hsub (d' := Handoff.Budgeted.receiveDepth Flag.Budgeted.setDepth)
    (by depth_lt) $$ HU with ⟨HF, Hmv, HUj⟩
  iapply lwp_fork (G := ({kl, kc} : OblIds).insert gj) (R := ∅) {gj}
    iprop(Obl.assigned gj 1 ∗
      Budget.unit {gj} 0 (Handoff.Budgeted.receiveDepth Flag.Budgeted.setDepth) ∗
      (γ.γd ↪VAR{.own (1 : Qp).half} gj))
    hl(v(&Handoff.receive) #b) hsub $$ [] [HT HK HG HF Hmv Agj HUj Gv]
  · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Agj, HUj, Gv⟩ HΦ'
    iapply lwp_mupd
    iapply Handoff.Budgeted.receive_spec (taskRank GF) 0 j b gj γ ℓh Flag.Budgeted.setDepth h₀
      [] $$ [HTj HKj HGj HUj Agj Gv]
    · iframe HTj HKj HGj HUj Agj Gv
      iexact Hh
    iintro %r ⟨-, HKj, -⟩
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
  iintro ⟨HT, ⟨HG, -⟩, HK⟩
  have hdiff : ∀ z, z ∈ ({kl, kc} : OblIds).insert gj \ {gj} ↔ z ∈ ({kl, kc} : OblIds) := by
    intro z
    simp at hgj ⊢
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  imod Obl.new ⊤ (.thread i) {kl, kc} {kl, kc} ℓf 1
    $$ [] HK HG with ⟨%g0, %hg0, HK, HG, Kg0, Ag0, Fg0, #Wg0⟩
  · iapply Par.le_thread
  imod Budget.gas_part (L' := 0) (Ordinals.Ordinal.lt_trans h₀ h₁) g0 $$ Fg0 HGas with
    ⟨HGas, HG0⟩
  gas_unit HB : Flag.Budgeted.initDepth at 0
  iapply FlagStable.Budgeted.init_spec 0 i (({kl, kc} : OblIds).insert g0) (.obl g0) ∅ ∅ ℓf _
    $$ [HT HG HB Kg0]
  · iframe HT HG HB Kg0
    iapply Par.le_obl (ℓq := ℓf) g0 (Ordinals.Ordinal.le_refl _) $$ Wg0
  iintro %x %k ⟨HT, HG, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod finallyI_discharge (E := ⊤) (.thread i) (({kl, kc} : OblIds).insert g0)
    (fun _ _ => CoPset.mem_full) (by simp) $$ HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · isplitl
    · iexists x, k, ℓf
      iexact Hflag
    · iexists b, γ, ℓh, Flag.Budgeted.setDepth
      iexact Hh
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ (({kl, kc} : OblIds).insert g0).erase kc ↔ z ∈ ({kl} : OblIds).insert g0 := by
    intro z
    simp at hg0 ⊢
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HGas := Budget.gas_subset _ _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HGas
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Handoff.send) #b v(&Flag.set) #x) HT
  have hg0' : g0 ∉ ({kl} : OblIds) := fun h => hg0 (by simp at h ⊢; simp [h])
  gas_unit HB : Handoff.Budgeted.sendDepth at 0
  iapply Handoff.Budgeted.send_spec (taskRank GF) 0 i b Flag.set hl_val(#x)
    (({kl} : OblIds).insert g0)
    (.obl g0) {k} {k} γ ℓh Flag.Budgeted.setDepth ℓf h₁ _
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
    · iapply (Budget.seed_singleton k ℓf).mpr $$ Fk
    isplitl
    · iapply isTask_set x k ℓf ℓh h₀ $$ Htk Hkk Hflag
    · iexact Hh
  iintro ⟨HT, HG, Kg0⟩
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
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold Handoff.vUnit
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #x) HT
  gas_unit HW : Flag.Budgeted.waitDepth
  iapply FlagStable.Budgeted.wait_spec L i x {kl} k ℓf h₂ _ $$ [HT HG HW]
  · iframe HT HG HW
    iexact Hflag
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  gas_step
  gas_step
  lwp_expr_simp
  iapply lwp_value_mupd'.mpr
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkl HFl with ⟨HT, #Hd⟩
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
    (∃ (b : Loc) (γ : HandoffName) (ℓ : Layer) (d : Depth), isHandoff (taskRank GF) b γ ℓ d))

instance flagAndHandoff_hasRank :
    HasRank (flagAndHandoff (GF := GF))
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero)))) := by
  unfold flagAndHandoff; infer_instance

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) : IProp GF :=
  iprop(∃ kl kc : OblId, finallyI returnN kl 1 (exits v1 @ i) ∗ finallyI flagN kc 1 flagAndHandoff ∗
    (thActive i ∗ thKids i {kl, kc} ∗ thCarriers i {kl, kc} ∗ oblKids kl ∅ ∗ oblKids kc ∅ ∗
      ⌜kl ≠ kc⌝ ∗ Budget.seed {kl, kc} mainLayer))

instance mainRes_hasRank (i : ThreadId) :
    HasRank (mainRes (GF := GF) i)
      (Rank.succ (Rank.succ (Rank.succ (Rank.succ (Rank.succ Rank.zero))))) := by
  unfold mainRes
  exact HasRank.of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.succ_le_iff.mpr
    (Rank.lt_succ_iff.mpr (Rank.zero_le _)))))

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
  imod Akl $$ %⊤ %returnN %iprop(True) %(exits v1 @ i) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with Ul
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ mainLayer 1 $$ [] HK HG with
    ⟨%kc, %hkc, HK, HG, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %flagN %iprop(True) %(flagAndHandoff (GF := GF)) %_ %_ %_ %inferInstance
    %inferInstance %inferInstance %inferInstance [] with Uc
  · ipureintro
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
    iapply (Budget.seed_pair hne _).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kl, %kc, HFl, HFc, HA, HK, HG, Hkl, Hkc, %hne, HF⟩
  imod Budget.seed_unit (L := 3) (by layer_lt) mainDepth $$ HF with HF
  imodintro
  iapply main_spec 1 2 3 (by layer_lt) (by layer_lt) (by layer_lt) i kl kc
    $$ [HT HA HK HG HF Hkl Hkc HFl HFc]
  · iframe
    ipureintro
    exact hne
  iintro %r ⟨-, Hd⟩
  iexact Hd

end Spec

/-! ## The guarantee -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [HandoffG GF] [FairChoices Idx]

/-- Inferred, with the guarantees of the flag and of the handoff as instances: the flag's
location and the handoff's cell are trace-visible, the names, layers and depths ghost. -/
theorem guar_mainRes (i : ThreadId) : ⊢@{IProp GF} mainRes i ⊨ₜ gMain i := by
  unfold mainRes gMain
  set_option synthInstance.maxSize 1024 in
  exact (intoGuar_exists_ghost (hP := mainRes_hasRank i) (hr := ⟨Rank.le_of_eq
    (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.succ_le_iff.mpr
      (Rank.lt_succ_iff.mpr (Rank.zero_le _)))))⟩) _ _).into_guar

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
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HG⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HK HG with ⟨HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes 0, HasRank.fits⟩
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
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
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
