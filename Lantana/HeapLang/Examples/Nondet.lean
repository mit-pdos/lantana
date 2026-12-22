/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Flag
public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Standard

/-! # Nested waits to a nondeterministic depth

`nest x n` sets the flag `x` after waiting for a flag `y` that a forked `nest y (n - 1)` sets, so
the waits are nested `n` deep; `nondet` chooses `n` with `chooseNat`. Since `Flag.wait` raises the
layer by one, `nest x n` needs fuel at layer `n`, and `nondet` at layer `ω`. The new flag's
obligation, whose fuel is chosen freely, pays for the forked thread, so the measure of `nest` does
not depend on the induction hypothesis, and `nest_spec` is proved by induction on `n.toNat`.
`nondet` chooses with no fairness assumption: its thread has no fair choice. As the main thread,
committed to return `1`, it returns `1` on every fair run (`adequacy`).

## Main statements
`nest_spec`, `nondet_spec`, `main_pre`, `adequacy`, `safety_adequacy` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Nondet
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (flagTk isFlag)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The programs -/

/-- `rec fn x n := if n ≤ 0 then set x else let y := init (); fork (fn y (n - 1)); wait y;
set x`. -/
def nest : Val :=
  hl_val(rec fn x n :=
    if n ≤ #0 then v(&Flag.set) x
    else
      let y := v(&Flag.init) #();
      fork(fn y (n - #1));
      v(&Flag.wait) y;
      v(&Flag.set) x)

/-- `λ _, let n := chooseNat; let x := init (); fork (nest x n); wait x`. -/
def nondet : Val :=
  hl_val(λ _,
    let n := chooseNat();
    let x := v(&Flag.init) #();
    fork(v(&nest) x n);
    v(&Flag.wait) x)

/-- The value `1`, which `nondet` returns. -/
abbrev v1 : Val := hl_val(#1)

/-- The namespace of the main thread's commitment to return. -/
abbrev returnN : Namespace := nroot.@"nondet_ret"

/-! ## The specifications -/

section Specs
variable {S : Sig}

/-- `nest x n` sets the flag `x`, discharging its obligation `k`, a child of the thread; the layer
grows with the nested waits, so the fuel `μ` of each obligation of the bill `D` of the thread,
whose children they are, is at layer `n`, the witness layer of `x`. -/
theorem nest_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (x : Loc) (n : Int) (k : OblId),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g (n.toNat : Layer) μ) ∗ thKids i D ∗ ⌜k ∈ D⌝ ∗
        oblKids k ∅ ∗ flagTk x k ∗ isFlag x k (n.toNat : Layer) }}
      hl(v(&nest) #x #n) @ i
    l{{ RET hl_val(#()); thCarriers i (D.erase k) ∗ thKids i (D.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μi, hinit⟩ := Flag.init_thread_spec (S := S)
  obtain ⟨μs, hset⟩ := Flag.set_spec (S := S)
  obtain ⟨μw, hwait⟩ := Flag.wait_spec (S := S)
  refine ⟨12 + μi + μs + μw, fun i D x n k => ?_⟩
  generalize hm : n.toNat = m
  induction m generalizing i D x n k with
  | zero =>
    lwp_start
    iintro ⟨HD, HF, HK, %hk, Hkk, Htk, #Hflag⟩ HΦ
    icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, -⟩
    icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
    icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, -⟩
    ihave HF := Obl.fuels_init _ _ _ $$ HF
    imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μs (Ordinal.zero_le _) $$ Hfs with Hfs
    lwp_rec
    lwp_pures
    rw [decide_eq_true (by omega : n ≤ 0)]
    lwp_pures
    iapply Sig.glwp_mupd
    lwp_apply hset i D x k _ (.thread i) D $$ [$HD $Hfs $HK $Hkk $Htk $Hflag] with
      ⟨HT, HD, HK, #Hd⟩
    · ipureintro
      exact hk
    imod Th.carriers_erase_discharged ⊤ i D k $$ HD Hd with HD
    imodintro
    iapply HΦ
    iframe HT HD HK Hd
  | succ m IH =>
    lwp_start
    iintro ⟨HD, HF, HK, %hk, Hkk, Htk, #Hflag⟩ HΦ
    icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfw⟩
    icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
    icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfi⟩
    ihave HF := Obl.fuels_init _ _ _ $$ HF
    imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μi (Ordinal.zero_le _) $$ Hfi with Hfi
    imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μs (Ordinal.zero_le _) $$ Hfs with Hfs
    lwp_rec
    lwp_pures
    rw [decide_eq_false (by omega : ¬ n ≤ 0)]
    lwp_pures
    -- The obligation `k₀` of the new flag pays the steps of this thread until the fork, its move
    -- to the forked thread, and the forked thread.
    lwp_apply hinit i D (m : Layer) (((3 : Nat) : Measure) + (1 + (1 + (12 + μi + μs + μw)))) D
      $$ [$HD $Hfi $HK] with %y %k₀ ⟨HT, HD, %hk₀, HK, Hkk₀, Hf₀, Htk₀, #Hflag₀⟩
    icases (Obl.fuel_add k₀ _ _ _).1 $$ Hf₀ with ⟨Hf₀, Hfj⟩
    icases (Obl.fuel_add k₀ _ _ _).1 $$ Hfj with ⟨Hmv, Hfj⟩
    icases Obl.fuels_add_nat _ (m₁ := 3) (m₂ := 4) rfl $$ HF with ⟨HF3, HF⟩
    ihave HF3 := Obl.fuels_insert _ k₀ _ _ $$ Hf₀ HF3
    ihave Hmv := Obl.fuels_singleton k₀ _ 1 $$ Hmv
    lwp_pures
    have hsub : ({k₀} : OblIds) ⊆ D.insert k₀ := fun z hz => by
      rw [Iris.Std.LawfulSet.mem_singleton] at hz
      exact OblIds.mem_insert.2 (.inl hz)
    lwp_fork {k₀} $$ [Hkk₀ Hfj Htk₀]
    · -- The forked thread: `n - 1`, then `nest y (n - 1)` by induction.
      iintro %j HTj HAj HKj HDj
      icases (Obl.fuel_add k₀ _ _ _).1 $$ Hfj with ⟨Hf1, Hfj⟩
      ihave Hf1 := Obl.fuels_singleton k₀ _ _ $$ Hf1
      ihave Hfj := (BigSepS.bigSepS_singleton
        (Φ := fun g => Obl.fuel g (m : Layer) (12 + μi + μs + μw))).2 $$ Hfj
      lwp_pures
      iapply Sig.glwp_mupd
      lwp_apply IH j {k₀} y (n - 1) k₀ (by omega) $$ [$HDj $Hfj $HKj $Hkk₀ $Htk₀ $Hflag₀] with
        ⟨-, -, HKj, -⟩
      · ipureintro
        exact OblIds.mem_insert.2 (.inl rfl)
      rw [OblIds.erase_singleton]
      imod Th.terminate ⊤ j $$ HAj HKj with Hdone
      imodintro
      iapply lwp.liftTerm_of_done $$ Hdone
    have hD : ∀ z, z ∈ D.insert k₀ \ {k₀} ↔ z ∈ D := fun z => by
      simp only [Iris.Std.LawfulSet.mem_diff, OblIds.mem_insert,
        Iris.Std.LawfulSet.mem_singleton]
      grind
    ihave HD := Th.carriers_congr hD $$ HD
    ihave HK := Par.kids_congr hD $$ HK
    lwp_pures
    rw [show ((m + 1 : Nat) : Layer) = (m : Layer).succ from rfl]
    lwp_apply hwait i D y k₀ (m : Layer) $$ [$HD $Hfw $Hflag₀] with ⟨HT, HD, -⟩
    lwp_pures
    iapply Sig.glwp_mupd
    lwp_apply hset i D x k _ (.thread i) D $$ [$HD $Hfs $HK $Hkk $Htk $Hflag] with
      ⟨HT, HD, HK, #Hd⟩
    · ipureintro
      exact hk
    imod Th.carriers_erase_discharged ⊤ i D k $$ HD Hd with HD
    imodintro
    iapply HΦ
    iframe HT HD HK Hd

/-- `nondet` returns `1` with the bill `D` of the thread and its children, which pay its steps:
`chooseNat` is not one of the fair choices of the signature, and the layer of `nest` depends on
the chosen `n`, so the fuel `μ` of each obligation of the bill is at layer `ω`. -/
theorem nondet_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds),
    (∀ f : S.Idx, (FairChoices.choice f).thread ≠ i) →
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ω μ) ∗ thKids i D }}
      hl(v(&nondet) #()) @ i
    l{{ RET v1; thCarriers i D ∗ thKids i D }} := by
  obtain ⟨μi, hinit⟩ := Flag.init_thread_spec (S := S)
  obtain ⟨μw, hwait⟩ := Flag.wait_spec (S := S)
  obtain ⟨μn, hnest⟩ := nest_spec (S := S)
  refine ⟨9 + μi + μw, fun i D hi => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfw⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μi (Ordinal.zero_le _) $$ Hfi with Hfi
  unfold nondet
  lwp_pures
  icases Obl.fuels_add_nat _ (m₁ := 1) (m₂ := 7) rfl $$ HF with ⟨HF1, HF⟩
  ihave Hpre := stepPre_nil i D $$ HD HF1
  lwp_apply glwp_chooseNat hi $$ [$Hpre] with %n ⟨HT, HD, -⟩
  lwp_pures
  -- The obligation `k` of the flag pays the steps of this thread until the fork, its move to the
  -- forked thread, and the forked thread.
  lwp_apply hinit i D ((n : Int).toNat : Layer) (((3 : Nat) : Measure) + (1 + μn)) D
    $$ [$HD $Hfi $HK] with %x %k ⟨HT, HD, %hk, HK, Hkk, Hf, Htk, #Hflag⟩
  icases (Obl.fuel_add k _ _ _).1 $$ Hf with ⟨Hf, Hfj⟩
  icases (Obl.fuel_add k _ _ _).1 $$ Hfj with ⟨Hmv, Hfj⟩
  icases Obl.fuels_add_nat _ (m₁ := 3) (m₂ := 2) rfl $$ HF with ⟨HF3, HF⟩
  ihave HF3 := Obl.fuels_insert _ k _ _ $$ Hf HF3
  ihave Hmv := Obl.fuels_singleton k _ 1 $$ Hmv
  lwp_pures
  have hsub : ({k} : OblIds) ⊆ D.insert k := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  lwp_fork {k} $$ [Hkk Hfj Htk]
  · -- The forked thread: `nest x n`.
    iintro %j HTj HAj HKj HDj
    ihave Hfj := (BigSepS.bigSepS_singleton
      (Φ := fun g => Obl.fuel g ((n : Int).toNat : Layer) μn)).2 $$ Hfj
    iapply Sig.glwp_mupd
    lwp_apply hnest j {k} x n k $$ [$HDj $Hfj $HKj $Hkk $Htk $Hflag] with ⟨-, -, HKj, -⟩
    · ipureintro
      exact OblIds.mem_insert.2 (.inl rfl)
    rw [OblIds.erase_singleton]
    imod Th.terminate ⊤ j $$ HAj HKj with Hdone
    imodintro
    iapply lwp.liftTerm_of_done $$ Hdone
  have hD : ∀ z, z ∈ D.insert k \ {k} ↔ z ∈ D := fun z => by
    simp only [Iris.Std.LawfulSet.mem_diff, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton]
    grind
  ihave HD := Th.carriers_congr hD $$ HD
  ihave HK := Par.kids_congr hD $$ HK
  lwp_pures
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := ((n : Int).toNat : Layer).succ) μw
    (Ordinal.le_of_lt (Ordinal.ofNat_lt_omega ((n : Int).toNat + 1))) $$ Hfw with Hfw
  lwp_apply hwait i D x k _ $$ [$HD $Hfw $Hflag] with ⟨HT, HD, -⟩
  iapply HΦ
  iframe HT HD HK

end Specs

/-! ## The runs -/

/-- The main thread `i` returns `1`. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1))

/-! ## Adequacy -/

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&nondet) #())]

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

section Main
variable {S : Sig}

/-- The premise of the main thread at the initial state, when it has no fair choice: its
commitment `kr` to return `1` is allocated as a finally at layer `ω`, which guarantees that it
returns `1`, and from the finally the main thread runs `nondet` and terminates with `1`. -/
theorem main_pre (hi : ∀ f : S.Idx, (FairChoices.choice f).thread ≠ 0) :
    threadExpr 0 [] hl(v(&nondet) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] rMain 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&nondet) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v1⌝) }}) := by
  obtain ⟨μ, hnondet⟩ := nondet_spec (S := S)
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ ω μ $$ [] HK HD with
    ⟨%kr, -, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits v1 @ 0) with Hfr
  imodintro
  iexists 1, finallyI 0 returnN kr 1 (exits v1 @ 0)
  isplitr
  · unfold rMain
    iapply IntoGuarAt.into_guar
  iframe Hfr
  iintro Hfr
  imodintro
  iapply Sig.glwp_mupd
  ihave Fkr := (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g ω μ)).2 $$ Fkr
  iapply hnondet 0 {kr} hi [] $$ [$HT $HD $Fkr $HK]
  iintro ⟨HT, -, HK⟩
  imod Sig.terminate_finally 0 ⊤ v1 kr 0 returnN $$ HT HA HK Hkr Hfr with ⟨-, Hdone⟩
  imodintro
  isplitl
  · iexact Hdone
  ipureintro
  rfl

end Main

/-- In every fair behavior from the initial configuration, the main thread returns `1`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := heapSig) (main_pre nofun)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, no thread is ever stuck, and the main
thread, once it has terminated, has returned `1`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := heapSig) (fun v => v = v1) (main_pre nofun)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

end Lantana.HeapLang.Examples.Nondet

end
