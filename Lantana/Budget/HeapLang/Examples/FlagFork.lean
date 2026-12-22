/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagFork
public import Lantana.Budget.HeapLang.Lib.Flag

/-! # A flag set by a forked thread, paid by units

The example `Lantana.HeapLang.Examples.FlagFork` with a unit of a depth in place of fuel of a
measure. `main` has the depth `mainDepth`, above those of the functions it calls and forks, and is
paid by a unit of it for each of its two obligations `kr` and `kc`, in fuel of a layer `L` above
the flag's `0`. The flag's obligation `k` carries a unit of `mainDepth` at its layer, whose gas
pays with the thread's until the fork; the fork gives `k` the fuel of the forked thread's first
step and a unit of the depth of `set` (`Budget.unit_fork`). The commitments are made at
`mainLayer`, each with a seed, which funds `main` at the layer `1` (`mainRes`, `main_pre`). The
program, the properties of the runs, the initial configuration and the statements of the closed
theorems are the example's.

## Main statements
`mainDepth`, `main_spec`, `mainLayer`, `mainRes`, `guar_mainRes`, `main_pre`, `main_adequacy`,
`main_safety_adequacy`, `main_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagFork.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (flagTk isFlag)
open Lantana.HeapLang.Flag.Budgeted (initDepth setDepth waitDepth)
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The depth of `main`, which calls `init` and `wait` and forks `set`. -/
abbrev mainDepth : Depth := Depth.above [initDepth, setDepth, waitDepth]

/-! ## The specification -/

section Spec
variable {S : Sig}

/-- `main` returns `42` and keeps the commitment `kc` to make a flag. It is paid by a unit of
`mainDepth` for each obligation of the bill `{kr, kc}` of the thread, whose children they are, in
fuel of a layer `L` above the flag's `0`; `kr` stays a child of the thread. -/
theorem main_spec (L : Layer) (h : 0 < L) (i : ThreadId) (kr kc : OblId) :
    l{{ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} L mainDepth ∗ thKids i {kr, kc} ∗
        ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI 2 flagN kc 1 someFlag }}
      hl(v(&main) #()) @ i
    l{{ RET v42; thCarriers i {kr} ∗ thKids i {kr} }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hne, Hkc, Hfc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_pures
  gas_unit HB : initDepth
  lwp_apply Flag.Budgeted.init_thread_spec L i {kr, kc} 0 mainDepth {kr, kc} $$ [$HD $HB $HK] with
    %x %k ⟨HT, HD, %hk, HK, Hkk, HBk, Htk, #Hflag⟩
  imod Level.finallyI_discharge_mupd (E := ⊤) (.thread i) (({kr, kc} : OblIds).insert k)
    (by simp) $$ HK Hkc Hfc [] with ⟨-, HK, #Hdc⟩
  · iexists x, k, 0
    iexact Hflag
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HD Hdc with HD
  imod Budget.enter $$ HBk with HGk
  gas_pures
  have hsub : ({k} : OblIds) ⊆ (({kr, kc} : OblIds).insert k).erase kc := fun z hz => by
    simp only [OblIds.mem_erase, OblIds.mem_insert, OblIds.mem_pair,
      Iris.Std.LawfulSet.mem_singleton] at hk hz ⊢
    grind
  gas_unit HU at 0
  imod Budget.unit_fork hsub (d' := setDepth) (by depth_lt) $$ HU with ⟨HF, Hmv, HUk⟩
  lwp_fork {k} $$ [Hkk HUk Htk]
  · iintro %j HTj HAj HKj HDj
    iapply Sig.glwp_mupd
    lwp_apply Flag.Budgeted.set_spec 0 j {k} x k 0 (.thread j) {k} $$
      [$HDj $HUk $HKj $Hkk $Htk $Hflag] with ⟨-, -, HKj, -⟩
    · ipureintro
      exact OblIds.mem_insert.2 (.inl rfl)
    rw [OblIds.erase_singleton]
    imod Th.terminate ⊤ j $$ HAj HKj with Hdone
    imodintro
    iapply lwp.liftTerm_of_done $$ Hdone
  · have hD : ∀ z, z ∈ (({kr, kc} : OblIds).insert k).erase kc \ {k} ↔ z ∈ ({kr} : OblIds) := by
      intro z
      simp only [Iris.Std.LawfulSet.mem_diff, OblIds.mem_erase, OblIds.mem_insert,
        OblIds.mem_pair, Iris.Std.LawfulSet.mem_singleton] at hk ⊢
      grind
    have hkr : ({kr} : OblIds) ⊆ {kr, kc} := fun z hz => by
      simp only [Iris.Std.LawfulSet.mem_singleton] at hz
      exact OblIds.mem_insert.2 (.inl hz)
    ihave HD := Th.carriers_congr hD $$ HD
    ihave HK := Par.kids_congr hD $$ HK
    ihave HGas := Budget.gas_subset _ _ hkr $$ HGas
    gas_pures
    gas_unit HW : waitDepth
    lwp_apply Flag.Budgeted.wait_spec L i {kr} x k 0 h $$ [$HD $HW $Hflag] with ⟨HT, HD, -⟩
    gas_pures
    lwp_value
    imodintro
    iapply HΦ
    iframe HT HD HK

/-- The layer of the obligations of the main thread, above the layer `1` of the funds of `main`. -/
abbrev mainLayer : Layer := 2

/-- The commitments of the main thread `i`, `kr` to return `42` and `kc` to make a flag, as
finallys, with its bill, the seed of its funds and its children. -/
def mainRes (i : ThreadId) : S.iProp :=
  iprop(∃ kr kc : OblId, finallyI 0 returnN kr 1 (exits v42 @ i) ∗
    finallyI 2 flagN kc 1 someFlag ∗
    (thCarriers i {kr, kc} ∗ Budget.seed {kr, kc} mainLayer ∗ thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗
      oblKids kr ∅ ∗ oblKids kc ∅))

end Spec

/-! ## The guarantee -/

section Guarantee
variable {S : Sig}

/-- Checked at the level above the finallys, the flag's guarantee at the level of the content of
its finally. -/
theorem guar_mainRes (i : ThreadId) : ⊢ mainRes (S := S) i ⊨ₜ[3] gMain i := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy -/

section Main
variable {S : Sig}

/-- The premise of the main thread at the initial state: the commitments are allocated as
finallys at `mainLayer`, each with one unit of fuel, the seed of the funds of `main`; their
resource guarantees the property of the runs, and from it the main thread runs `main`, keeps both
commitments and terminates with `42`. -/
theorem main_pre :
    threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] rMain 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v42⌝) }}) := by
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ mainLayer 1 $$ [] HK HD with
    ⟨%kc, -, HK, HD, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %2 %flagN %someFlag with Hfc
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ mainLayer 1 $$ [] HK HD with
    ⟨%kr, %hkr, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits v42 @ 0) with Hfr
  have hne : kr ≠ kc := fun h => hkr (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists 3, mainRes 0
  isplitr
  · iapply guarAt_weaken (gMain_external_subset 0)
    iapply guar_mainRes
  unfold mainRes
  isplitl [Hfr Hfc HD Fkc Fkr HK Hkr Hkc]
  · iexists kr, kc
    iframe Hfr Hfc HD HK Hkr Hkc
    isplitl
    · iapply (Budget.seed_pair hne _).2
      iframe Fkr Fkc
    ipureintro
    exact hne
  iintro ⟨%kr, %kc, Hfr, Hfc, HD, HF, HK, %hne, Hkr, Hkc⟩
  imod Budget.seed_unit (L := 1) (by layer_lt) mainDepth $$ HF with HB
  imodintro
  iapply Sig.glwp_mupd
  iapply main_spec 1 (by layer_lt) 0 kr kc [] $$ [$HT $HD $HB $HK $Hkc $Hfc]
  · ipureintro
    exact hne
  iintro ⟨HT, HD, HK⟩
  imod Sig.terminate_finally 0 ⊤ v42 kr 0 returnN $$ HT HA HK Hkr Hfr with ⟨-, Hdone⟩
  imodintro
  isplitl
  · iexact Hdone
  ipureintro
  rfl

end Main

/-- In every fair behavior from the initial configuration, the main thread returns `42`, and from
some point on a location is always `0` until `1`, or `1`. -/
theorem main_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := heapSig) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, no thread is ever stuck, and the main
thread, once it has terminated, has returned `42`. -/
theorem main_safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v42) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := heapSig) (fun v => v = v42) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- In every fair behavior from the initial configuration, the main thread returns `42`, from some
point on a location is always `0` until `1`, or `1`, no thread is ever stuck, and the main thread,
once it has terminated, has returned `42`. -/
theorem main_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ safetyIris 0 (fun _ v => v = v42) τ :=
  Sig.plwp_adequacy_temporal_safety_main (S := heapSig) (fun v => v = v42) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

end Lantana.HeapLang.Examples.FlagFork.Budgeted

end
