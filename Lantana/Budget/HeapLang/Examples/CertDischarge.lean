/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.CertDischarge
public import Lantana.Budget.HeapLang.Tactics

/-! # A discharge before a store, with temporal formulas nested in the content, paid by units

The example `Lantana.HeapLang.Examples.CertDischarge` with a unit of a depth in place of fuel of a
measure. `main` calls nothing and has the depth `mainDepth`; it is paid by a unit of it for each of
its two obligations `kq` and `kf`, in fuel of any layer `L`. The commitments are made at
`mainLayer`, each with a seed, which funds `main` at the layer `0` (`mainRes`, `main_pre`). The
program, the content and its guarantee, the properties of the runs, the initial configuration and
the statements of the closed theorems are the example's.

## Main statements
`mainDepth`, `main_spec`, `mainLayer`, `mainRes`, `guar_mainRes`, `main_pre`, `adequacy`,
`safety_adequacy`, `liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.CertDischarge.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The depth of `main`, which calls nothing. -/
abbrev mainDepth : Depth := Depth.above []

/-! ## The specification -/

section Spec
variable {S : Sig}

/-- `main x y` returns `()` with the commitments on its children `kq` and `kf` discharged on the
way, `kq` before the second store and `kf` after it; it is paid by a unit of `mainDepth` for each
obligation of the bill `{kq, kf}` of the thread, in fuel of any layer `L`. -/
theorem main_spec (L : Layer) (i : ThreadId) (kq kf : OblId) (x y : Loc) :
    l{{ thCarriers i {kq, kf} ∗ Budget.unit {kq, kf} L mainDepth ∗ thKids i {kq, kf} ∗
        ⌜kq ≠ kf⌝ ∗ oblKids kq ∅ ∗ oblKids kf ∅ ∗ x ↦ v0 ∗ y ↦ v7 ∗
        finallyI 1 qN kq 1 (cdQ x y kf) ∗ finallyI 0 fN kf 1 (x ↦ v2) }}
      hl(v(&main) #x #y) @ i
    l{{ RET hl_val(#()); thCarriers i ∅ ∗ thKids i ∅ ∗ x ↦ v2 }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hne, Hkq, Hkf, Hx, Hy, HQ, HFf⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_pures
  gas_fuel HF
  lwp_store
  gas_pures
  -- The always on `y ↦ 7` and the discharge of `kq`, in the update before the second store.
  imod Level.alwaysI_alloc (G := G) (E := ⊤) (s := 0) (N := alwaysN) (p := code(y ↦ v7)) $$ Hy
    with #HA
  imod Level.finallyI_discharge_mupd (G := G) (E := ⊤) (.thread i) {kq, kf}
    (OblIds.mem_insert.2 (.inl rfl)) $$ HK Hkq HQ [Hx HFf] with ⟨⟨Hx, -, HFf⟩, HK, #Dq⟩
  · iframe Hx HFf HA
  imod Th.carriers_erase_discharged ⊤ i _ kq $$ HD Dq with HD
  have hD : ∀ z, z ∈ ({kq, kf} : OblIds).erase kq ↔ z ∈ ({kf} : OblIds) := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_pair, Iris.Std.LawfulSet.mem_singleton]
    grind
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  ihave HGas := Budget.gas_subset (K' := {kf}) _ _
    (fun z hz => (OblIds.mem_erase.1 ((hD z).2 hz)).2) $$ HGas
  gas_fuel HF
  lwp_store
  gas_pures
  lwp_value
  -- The nested commitment.
  imod Level.finallyI_discharge_mupd (G := G) (E := ⊤) (.thread i) {kf}
    (OblIds.mem_insert.2 (.inl rfl)) $$ HK Hkf HFf [Hx] with ⟨Hx, HK, #Df⟩
  · iexact Hx
  imod Th.carriers_erase_discharged ⊤ i _ kf $$ HD Df with HD
  rw [OblIds.erase_singleton]
  imodintro
  iapply HΦ
  iframe HT HD HK Hx

/-- The layer of the commitments of the main thread, whose seeds fund `main` at the layer `0`. -/
abbrev mainLayer : Layer := 1

/-- The commitments `kq` and `kf` of the main thread `i`, the initial heap and the thread's
children, bill and the seeds of its obligations. -/
def mainRes (x y : Loc) (i : ThreadId) (kq kf : OblId) : S.iProp :=
  iprop(finallyI 1 qN kq 1 (cdQ x y kf) ∗ finallyI 0 fN kf 1 (x ↦ v2) ∗ x ↦ v0 ∗ y ↦ v7 ∗
    (thKids i {kq, kf} ∗ thCarriers i {kq, kf} ∗ oblKids kq ∅ ∗ oblKids kf ∅ ∗ ⌜kq ≠ kf⌝ ∗
      Budget.seed {kq, kf} mainLayer))

end Spec

/-! ## The guarantee -/

/-- Checked at the level above the first commitment's, part by part. -/
theorem guar_mainRes {S : Sig} (x y : Loc) (i : ThreadId) (kq kf : OblId) :
    ⊢ mainRes (S := S) x y i kq kf ⊨ₜ[2] gMain x y := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

/-! ## The premise of the adequacy theorems -/

section Premise
variable {S : Sig}

/-- The premise of the adequacy theorems at the initial configuration: the commitments are
allocated at `mainLayer`, `kf` first since the content of `kq` names it, each with a seed; their
resource `mainRes` guarantees `gMain`, hence `rMain`; and from it the main thread pays the unit
of `main` from the seeds, runs `main` and terminates with `()`. -/
theorem main_pre : threadExpr 0 [] hl(v(&main) #x0 #y0) ⊢ thActive 0 -∗ thKids 0 ∅ -∗
    thCarriers 0 ∅ -∗ Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
    |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] rMain x0 y0) ∗ P ∗
      (P -∗ |={⊤}=>m LWP hl(v(&main) #x0 #y0) @ 0
        {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = hl_val(#())⌝) }}) := by
  iintro HT HA HK HD - Hh
  icases heap0_pointsTo $$ Hh with ⟨Hx, Hy⟩
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ mainLayer 1 $$ [] HK HD with
    ⟨%kf, -, HK, HD, Hkf, Fkf, -, Af⟩
  · iapply Par.le_thread
  imod Af $$ %⊤ %0 %fN %code(x0 ↦ v2) with Uf
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ mainLayer 1 $$ [] HK HD with
    ⟨%kq, %hkq, HK, HD, Hkq, Fkq, -, Aq⟩
  · iapply Par.le_thread
  imod Aq $$ %⊤ %1 %qN %(cdQ x0 y0 kf) with Uq
  have hne : kq ≠ kf := fun h => hkq (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists 2, mainRes x0 y0 0 kq kf
  isplitr
  · iapply (guar_mainRes x0 y0 0 kq kf).trans (guarAt_weaken (gMain_external_subset x0 y0))
  unfold mainRes
  isplitl [Uq Uf Hx Hy HK HD Hkq Hkf Fkq Fkf]
  · iframe Uq Uf Hx Hy HK HD Hkq Hkf
    isplitr
    · ipureintro
      exact hne
    iapply (Budget.seed_pair hne _).2
    iframe Fkq Fkf
  iintro ⟨HQ, HFf, Hx, Hy, HK, HD, Hkq, Hkf, -, HF⟩
  imod Budget.seed_unit (L := 0) (by layer_lt) mainDepth $$ HF with HB
  imodintro
  iapply Sig.glwp_mupd
  iapply main_spec 0 0 kq kf x0 y0 [] $$ [$HT $HD $HB $HK $Hkq $Hkf $Hx $Hy $HQ $HFf]
  · ipureintro
    exact hne
  iintro ⟨HT, -, HK, -⟩
  imod Th.terminate ⊤ 0 $$ HA HK with Hdone
  imodintro
  isplitl
  · iexact Hdone
  ipureintro
  rfl

end Premise

/-! ## Adequacy -/

/-- In every fair behavior from the initial configuration, eventually `x` holds `1` while `y`
holds `7` from then on and `x` later holds `2`, and eventually `x` holds `2`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain x0 y0 τ :=
  Sig.plwp_adequacy_temporal_main (S := heapSig) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, no thread is ever stuck, and once the
main thread has returned, its value is `()`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = hl_val(#())) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := heapSig) (fun v => v = hl_val(#())) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- Liveness and safety together, on the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain x0 y0 τ ∧ safetyIris 0 (fun _ v => v = hl_val(#())) τ :=
  Sig.plwp_adequacy_temporal_safety_main (S := heapSig) (fun v => v = hl_val(#())) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

end Lantana.HeapLang.Examples.CertDischarge.Budgeted

end
