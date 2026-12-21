/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Flag
public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Standard

/-! # A flag set by a forked thread

The program `main`: the main thread makes a flag, forks a thread that sets it, waits for it and
returns `42`. The main thread holds two obligations at layer `1`, `kr`, the commitment to return
`42`, and `kc`, the commitment to make a flag, each stored as a finally. The flag's obligation is
at layer `0`, below the fuel that waits for it, and moves to the forked thread with the fuel of
its steps. The guarantee of the commitments, `gMain`, is inferred: the flag's location is seen on
the trace, its obligation and its layer are not.

## Main statements
`main_spec`, `main_pre`, `main_adequacy`, `main_safety_adequacy`, `main_liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagFork
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (flagTk isFlag isFlagTr flagTrSpec)
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The program -/

/-- `λ _, let x := init (); fork (set x); wait x; 42`. -/
def main : Val :=
  hl_val(λ _,
    let x := v(&Flag.init) #();
    fork(v(&Flag.set) x);
    v(&Flag.wait) x;
    #42)

/-- The value `42`. -/
abbrev v42 : Val := hl_val(#42)

/-- The namespace of the main thread's commitment to return. -/
abbrev returnN : Namespace := nroot.@"flag_fork_ret"

/-- The namespace of the main thread's commitment to make a flag. -/
abbrev flagN : Namespace := nroot.@"flag_fork_flag"

/-! ## The specification -/

section Spec
variable {S : Sig}

/-- What the main thread commits to: a flag exists. -/
abbrev someFlag : S.Code := code(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ)

/-- `main` returns `42` and keeps the commitment `kc` to make a flag. Its steps are paid by the
bill `{kr, kc}` of the thread, whose children they are, with the fuel `μ` of each at layer `1`;
`kr` stays a child of the thread. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    l{{ thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 1 μ) ∗
        thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI 2 flagN kc 1 someFlag }}
      hl(v(&main) #()) @ i
    l{{ RET v42; thCarriers i {kr} ∗ thKids i {kr} }} := by
  obtain ⟨μi, hinit⟩ := Flag.init_thread_spec (S := S)
  obtain ⟨μs, hset⟩ := Flag.set_spec (S := S)
  obtain ⟨μw, hwait⟩ := Flag.wait_spec (S := S)
  refine ⟨10 + μi + μw, fun i kr kc => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hne, Hkc, Hfc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfw⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μi (Ordinal.zero_le _) $$ Hfi with Hfi
  unfold main
  lwp_pures
  lwp_apply hinit i {kr, kc} 0 (((5 : Nat) : Measure) + (1 + μs)) {kr, kc} $$ [$HD $Hfi $HK] with
    %x %k ⟨HT, HD, %hk, HK, Hkk, Hf, Htk, #Hflag⟩
  imod Level.finallyI_discharge_mupd (E := ⊤) (.thread i) (({kr, kc} : OblIds).insert k)
    (by simp) $$ HK Hkc Hfc [] with ⟨-, HK, #Hdc⟩
  · iexists x, k, 0
    iexact Hflag
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HD Hdc with HD
  icases (Obl.fuel_add k _ _ _).1 $$ Hf with ⟨Hf, Hfs⟩
  icases (Obl.fuel_add k _ _ _).1 $$ Hfs with ⟨Hmv, Hfs⟩
  icases Obl.fuels_add_nat _ (m₁ := 5) (m₂ := 4) rfl $$ HF with ⟨HF2, HF⟩
  ihave HF2 := Obl.fuels_insert _ k 0 _ $$ Hf HF2
  ihave HF2 := Obl.fuels_erase kc _ _ $$ HF2
  ihave Hmv := Obl.fuels_singleton k 0 1 $$ Hmv
  lwp_pures
  have hsub : ({k} : OblIds) ⊆ (({kr, kc} : OblIds).insert k).erase kc := fun z hz => by
    rw [show ({kr, kc} : OblIds) = ({kc} : OblIds).insert kr from rfl] at hk ⊢
    simp only [OblIds.mem_erase, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton] at hk hz ⊢
    grind
  lwp_fork {k} $$ [Hkk Hfs Htk]
  · iintro %j HTj HAj HKj HDj
    iapply Sig.glwp_mupd
    ihave Hfs := (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 0 μs)).2 $$ Hfs
    lwp_apply hset j {k} x k 0 (.thread j) {k} $$ [$HDj $Hfs $HKj $Hkk $Htk $Hflag] with
      ⟨-, -, HKj, -⟩
    · ipureintro
      exact OblIds.mem_insert.2 (.inl rfl)
    rw [OblIds.erase_singleton]
    imod Th.terminate ⊤ j $$ HAj HKj with Hdone
    imodintro
    iapply lwp.liftTerm_of_done $$ Hdone
  · have hD : ∀ z, z ∈ (({kr, kc} : OblIds).insert k).erase kc \ {k} ↔ z ∈ ({kr} : OblIds) := by
      intro z
      rw [show ({kr, kc} : OblIds) = ({kc} : OblIds).insert kr from rfl] at hk ⊢
      simp only [Iris.Std.LawfulSet.mem_diff, OblIds.mem_erase, OblIds.mem_insert,
        Iris.Std.LawfulSet.mem_singleton] at hk ⊢
      grind
    have hkr : ({kr} : OblIds) ⊆ {kr, kc} := fun z hz => by
      simp only [Iris.Std.LawfulSet.mem_singleton] at hz
      exact OblIds.mem_insert.2 (.inl hz)
    ihave HD := Th.carriers_congr hD $$ HD
    ihave HK := Par.kids_congr hD $$ HK
    ihave HF := Obl.fuels_subset _ hkr $$ HF
    ihave Hfw := BigSepS.bigSepS_subseteq hkr $$ Hfw
    rw [Ordinal.one_eq_succ_zero]
    lwp_pures
    lwp_apply hwait i {kr} x k 0 $$ [$HD $Hfw $Hflag] with ⟨HT, HD, -⟩
    lwp_pures
    lwp_value
    imodintro
    iapply HΦ
    iframe HT HD HK

/-- The commitments of the main thread `i`, `kr` to return `42` and `kc` to make a flag, as
finallys, with its bill, their fuel `μ` and its children. -/
def mainRes (i : ThreadId) (μ : Measure) : S.iProp :=
  iprop(∃ kr kc : OblId, finallyI 0 returnN kr 1 (exits v42 @ i) ∗
    finallyI 2 flagN kc 1 someFlag ∗
    (thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 1 μ) ∗
      thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅))

end Spec

/-! ## The runs and the guarantee -/

/-- The main thread `i` returns `42`, and a flag is made that is always `0` until `1`, or `1`. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v42)) ∧ₜ ◇ₜ (∃ₜ x : Loc, isFlagTr x)

/-- What the commitments guarantee: eventually the main thread has returned `42`, and eventually
a flag exists; the obligations and the resources do not show. -/
def gMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v42)) ∧ₜ ◇ₜ (∃ₜ x : Loc, flagTrSpec x) ∧ₜ ⌜True⌝ₜ

theorem gMain_external_subset (i : ThreadId) : gMain i ⊆ rMain i := by
  intro τ ⟨hr, ⟨m, hm, ⟨x, hx⟩, hb⟩, _⟩
  exact ⟨hr, m, hm, ⟨x, Flag.flagTrSpec_external_subset x _ hx⟩, hb⟩

section Guarantee
variable {S : Sig}

/-- Checked at the level above the finallys, the flag's guarantee at the level of the content of
its finally. -/
theorem guar_mainRes (i : ThreadId) (μ : Measure) : ⊢ mainRes (S := S) i μ ⊨ₜ[3] gMain i := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy -/

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #())]

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

section Main
variable {S : Sig}

/-- The premise of the main thread at the initial state: the commitments are allocated as
finallys, their resource guarantees the property of the runs, and from it the main thread runs
`main`, keeps both commitments and terminates with `42`. -/
theorem main_pre :
    threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] rMain 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v42⌝) }}) := by
  obtain ⟨μ, hmain⟩ := main_spec (S := S)
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ 1 μ $$ [] HK HD with
    ⟨%kc, -, HK, HD, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %2 %flagN %someFlag with Hfc
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ 1 μ $$ [] HK HD with
    ⟨%kr, %hkr, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits v42 @ 0) with Hfr
  have hne : kr ≠ kc := fun h => hkr (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists 3, mainRes 0 μ
  isplitr
  · iapply guarAt_weaken (gMain_external_subset 0)
    iapply guar_mainRes
  unfold mainRes
  isplitl [Hfr Hfc HD Fkc Fkr HK Hkr Hkc]
  · iexists kr, kc
    iframe Hfr Hfc HD HK Hkr Hkc
    isplitl
    · iapply (OblIds.bigSepS_insert hkr).2
      iframe Fkr
      iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 1 μ)).2 $$ Fkc
    ipureintro
    exact hne
  iintro ⟨%kr, %kc, Hfr, Hfc, HD, HF, HK, %hne, Hkr, Hkc⟩
  imodintro
  iapply Sig.glwp_mupd
  iapply hmain 0 kr kc [] $$ [$HT $HD $HF $HK $Hkc $Hfc]
  · ipureintro
    exact hne
  iintro ⟨HT, HD, HK⟩
  imod Level.finallyI_discharge_mupd (E := ⊤) (.thread 0) {kr} (OblIds.mem_insert.2 (.inl rfl))
    $$ HK Hkr Hfr [HT] with ⟨HT, HK, -⟩
  · iexact HT
  rw [OblIds.erase_singleton]
  imod Th.terminate ⊤ 0 $$ HA HK with Hdone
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

end Lantana.HeapLang.Examples.FlagFork

end
