/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Printing
public import Lantana.HeapLang.Sig.Standard
public import Lantana.HeapLang.TemporalLaws

/-! # A discharge before a store, with temporal formulas nested in the content

The finally on `kq` holds the code `cdQ x y kf`: `x ↦ 1`, an always on `y ↦ 7` and the finally on
`kf` of `x ↦ 2`. It is discharged in the model update before the store `x ← #2`, which destroys
`x ↦ 1`; the always on `y ↦ 7` is allocated in the same update, and the nested finally is
discharged after the store. The guarantee of the finally on `kq` keeps the nested always and
eventually (`guar_cdQ`). The example needs no resource of its own: the points-to, the always and
the finallys are those of every signature, and it closes at `heapSig`.

## Main statements
`main_spec`, `guar_cdQ`, `guar_mainRes`, `main_pre`, `adequacy`, `safety_adequacy`,
`liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.CertDischarge
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The program -/

/-- `λ x y, x ← 1; x ← 2; ()`. -/
def main : Val := hl_val(λ x y, x ← #1; x ← #2; #())

/-- The value `0`, held by `x` at the start. -/
abbrev v0 : Val := hl_val(#0)

/-- The value `1`, stored in `x` first. -/
abbrev v1 : Val := hl_val(#1)

/-- The value `2`, stored in `x` second. -/
abbrev v2 : Val := hl_val(#2)

/-- The value `7`, held by `y` throughout. -/
abbrev v7 : Val := hl_val(#7)

/-- The namespace of the first commitment (on `kq`). -/
abbrev qN : Namespace := nroot.@"cert_discharge_q"

/-- The namespace of the nested commitment (on `kf`). -/
abbrev fN : Namespace := nroot.@"cert_discharge_f"

/-- The namespace of the always on `y ↦ 7`. -/
abbrev alwaysN : Namespace := nroot.@"cert_discharge_always"

/-! ## The content and its guarantee -/

section Content
variable {S : Sig}

/-- The content of the first commitment: the state at the discharge, an always allocated in the
same update, and the second commitment. -/
abbrev cdQ (x y : Loc) (kf : OblId) : S.Code :=
  code(x ↦ v1 ∗ alwaysI 0 alwaysN (y ↦ v7) ∗ finallyI 0 fN kf 1 (x ↦ v2))

/-- What the content of the first commitment guarantees. -/
abbrev cdQSpec (x y : Loc) : TrProp (EventCfg Exp State Empty) :=
  pointsToTr x v1 ∧ₜ □ₜ pointsToTr y v7 ∧ₜ ◇ₜ pointsToTr x v2

/-- The first commitment guarantees that eventually the guarantee of its content holds, inferred
part by part. -/
theorem guar_cdQ (x y : Loc) (kq kf : OblId) :
    ⊢ finallyI 1 qN kq 1 (cdQ (S := S) x y kf) ⊨ₜ[2] ◇ₜ cdQSpec x y :=
  GuarOfAt.guar_of

end Content

/-! ## The specification -/

section Spec
variable {S : Sig}

/-- `main x y` returns `()` with the commitments on its children `kq` and `kf` discharged on the
way, `kq` before the second store and `kf` after it; its steps are paid by the bill `{kq, kf}`
of the thread, with the fuel `μ` of each at layer `0`. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kq kf : OblId) (x y : Loc),
    l{{ thCarriers i {kq, kf} ∗ ([∗set] g ∈ ({kq, kf} : OblIds), Obl.fuel g 0 μ) ∗
        thKids i {kq, kf} ∗ ⌜kq ≠ kf⌝ ∗ oblKids kq ∅ ∗ oblKids kf ∅ ∗ x ↦ v0 ∗ y ↦ v7 ∗
        finallyI 1 qN kq 1 (cdQ x y kf) ∗ finallyI 0 fN kf 1 (x ↦ v2) }}
      hl(v(&main) #x #y) @ i
    l{{ RET hl_val(#()); thCarriers i ∅ ∗ thKids i ∅ ∗ x ↦ v2 }} := by
  refine ⟨9, fun i kq kf x y => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hne, Hkq, Hkf, Hx, Hy, HQ, HFf⟩ HΦ
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold main
  lwp_pures
  lwp_store
  lwp_pures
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
  ihave HF := Obl.fuels_subset _ (K' := {kf}) (fun z hz => (OblIds.mem_erase.1 ((hD z).2 hz)).2)
    $$ HF
  lwp_store
  lwp_pures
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

/-- The commitments `kq` and `kf` of the main thread `i`, the initial heap and the thread's
children, bill and fuel. -/
def mainRes (x y : Loc) (i : ThreadId) (kq kf : OblId) (μ : Measure) : S.iProp :=
  iprop(finallyI 1 qN kq 1 (cdQ x y kf) ∗ finallyI 0 fN kf 1 (x ↦ v2) ∗ x ↦ v0 ∗ y ↦ v7 ∗
    (thKids i {kq, kf} ∗ thCarriers i {kq, kf} ∗ oblKids kq ∅ ∗ oblKids kf ∅ ∗ ⌜kq ≠ kf⌝ ∗
      [∗set] g ∈ ({kq, kf} : OblIds), Obl.fuel g 0 μ))

end Spec

/-! ## The runs and the guarantee -/

/-- Eventually `x` holds `1` while `y` holds `7` from then on and `x` later holds `2`; and
eventually `x` holds `2`. -/
def rMain (x y : Loc) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ (pointsToTr x v1 ∧ₜ □ₜ pointsToTr y v7 ∧ₜ ◇ₜ pointsToTr x v2) ∧ₜ ◇ₜ pointsToTr x v2

/-- What the resources guarantee; the content of the first commitment keeps its nested always
and eventually. -/
def gMain (x y : Loc) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ cdQSpec x y ∧ₜ ◇ₜ pointsToTr x v2 ∧ₜ pointsToTr x v0 ∧ₜ pointsToTr y v7 ∧ₜ ⌜True⌝ₜ

theorem gMain_external_subset (x y : Loc) : gMain x y ⊆ rMain x y :=
  fun _ ⟨h₁, h₂, _⟩ => ⟨h₁, h₂⟩

/-- Checked at the level above the first commitment's, part by part. -/
theorem guar_mainRes {S : Sig} (x y : Loc) (i : ThreadId) (kq kf : OblId) (μ : Measure) :
    ⊢ mainRes (S := S) x y i kq kf μ ⊨ₜ[2] gMain x y := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

/-! ## The initial configuration -/

/-- The location `x`. -/
abbrev x0 : Loc := ⟨0⟩

/-- The location `y`. -/
abbrev y0 : Loc := ⟨1⟩

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #x0 #y0)]

/-- The initial state: `x` holds `0` and `y` holds `7`. -/
abbrev σ0 : State :=
  ⟨Iris.Std.insert (Iris.Std.insert (∅ : HeapF (Option Val)) y0 (some v7)) x0 (some v0)⟩

theorem heap0_pointsTo {S : Sig} : S.heapPointsTo σ0 ⊢ x0 ↦ v0 ∗ y0 ↦ v7 := by
  refine (BigSepM.bigSepM_insert ?_).1.trans (sep_mono_right ?_)
  · rw [Iris.Std.LawfulPartialMap.get?_insert, Iris.Std.get?_empty]
    decide
  · exact (BigSepM.bigSepM_insert (Iris.Std.get?_empty _)).1.trans sep_elim_left

/-! ## The premise of the adequacy theorems -/

section Premise
variable {S : Sig}

/-- The premise of the adequacy theorems at the initial configuration: the commitments are
allocated, `kf` first since the content of `kq` names it; their resource `mainRes` guarantees
`gMain`, hence `rMain`; and from it the main thread runs `main` and terminates with `()`. -/
theorem main_pre : threadExpr 0 [] hl(v(&main) #x0 #y0) ⊢ thActive 0 -∗ thKids 0 ∅ -∗
    thCarriers 0 ∅ -∗ Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
    |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] rMain x0 y0) ∗ P ∗
      (P -∗ |={⊤}=>m LWP hl(v(&main) #x0 #y0) @ 0
        {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = hl_val(#())⌝) }}) := by
  obtain ⟨μ, hmain⟩ := main_spec (S := S)
  iintro HT HA HK HD - Hh
  icases heap0_pointsTo $$ Hh with ⟨Hx, Hy⟩
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ 0 μ $$ [] HK HD with
    ⟨%kf, -, HK, HD, Hkf, Fkf, -, Af⟩
  · iapply Par.le_thread
  imod Af $$ %⊤ %0 %fN %code(x0 ↦ v2) with Uf
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ 0 μ $$ [] HK HD with
    ⟨%kq, %hkq, HK, HD, Hkq, Fkq, -, Aq⟩
  · iapply Par.le_thread
  imod Aq $$ %⊤ %1 %qN %(cdQ x0 y0 kf) with Uq
  have hne : kq ≠ kf := fun h => hkq (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists 2, mainRes x0 y0 0 kq kf μ
  isplitr
  · iapply (guar_mainRes x0 y0 0 kq kf μ).trans (guarAt_weaken (gMain_external_subset x0 y0))
  unfold mainRes
  isplitl [Uq Uf Hx Hy HK HD Hkq Hkf Fkq Fkf]
  · iframe Uq Uf Hx Hy HK HD Hkq Hkf
    isplitr
    · ipureintro
      exact hne
    iapply (OblIds.bigSepS_insert hkq).2
    iframe Fkq
    iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 0 μ)).2 $$ Fkf
  iintro ⟨HQ, HFf, Hx, Hy, HK, HD, Hkq, Hkf, -, HF⟩
  imodintro
  iapply Sig.glwp_mupd
  iapply hmain 0 kq kf x0 y0 [] $$ [$HT $HD $HF $HK $Hkq $Hkf $Hx $Hy $HQ $HFf]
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

end Lantana.HeapLang.Examples.CertDischarge

end
