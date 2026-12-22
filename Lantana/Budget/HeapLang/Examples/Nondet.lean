/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Nondet
public import Lantana.Budget.HeapLang.Lib.Flag

/-! # Nested waits to a nondeterministic depth, paid by units

The example `Lantana.HeapLang.Examples.Nondet` with a unit of a depth in place of fuel of a
measure. `nest x n` has the depth `nestDepth` and is paid by a unit of it for each obligation of
the bill of the thread, in fuel of a layer `L` at or above `n`, the witness layer of `x`. The flag
of a pass is at the layer below; its obligation carries a unit of `nestFlagDepth`, which pays,
with the thread's, the steps until the fork and the unit of the forked thread, of the depth
`nestForkDepth`. `nondet` has the depth `nondetDepth`, above that of `nest`, which it forks, and
is paid in fuel of a layer at or above `ω`, since the chosen `n` is the layer of the waits of
`nest`. Its choice is a step like any other, paid by the gas of the thread (`gas_fuel`); its flag's
obligation carries a unit of `nondetDepth`, whose gas pays, with the thread's, the steps until
the fork and the unit of the forked `nest` (`Budget.unit_fork`). The commitment of the main
thread is made at `mainLayer`, above `ω`, with a seed, which funds `nondet` at `ω` (`main_pre`).
The programs, the property of the runs, the initial configuration and the statements of the
closed theorems are the example's.

## Main statements
`nestDepth`, `nestForkDepth`, `nestFlagDepth`, `nondetDepth`, `nest_spec`, `nondet_spec`,
`mainLayer`, `main_pre`, `adequacy`, `safety_adequacy` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Nondet.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (flagTk isFlag)
open Lantana.HeapLang.Flag.Budgeted (initDepth setDepth waitDepth)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The depths -/

/-- The depth of `nest`, which calls `Flag.init`, `Flag.wait` and `Flag.set`. -/
abbrev nestDepth : Depth := Depth.above [initDepth, waitDepth, setDepth]

/-- The depth of the thread that `nest` forks, `nest y (n - 1)`: a step, then a call of `nest`. -/
abbrev nestForkDepth : Depth := Depth.above [nestDepth]

/-- The depth of the unit that the obligation of the flag made by `nest` carries: a unit of
`nestDepth`, whose gas pays for the obligation in `nest` until the fork, and the unit of the forked
thread. -/
abbrev nestFlagDepth : Depth := Depth.above [nestDepth, nestForkDepth]

/-- The depth of `nondet`, which calls `Flag.init` and `Flag.wait` and forks `nest`. -/
abbrev nondetDepth : Depth := Depth.above [initDepth, waitDepth, nestDepth]

/-! ## The specifications -/

section Specs
variable {S : Sig}

/-- `nest x n` sets the flag `x`, discharging its obligation `k`, a child of the thread; it is paid
by a unit of `nestDepth` for each obligation of the bill `D` of the thread, whose children they
are, in fuel of a layer `L` at or above `n`, the witness layer of `x`: the waits are nested below
it. -/
theorem nest_spec (L : Layer) (i : ThreadId) (D : OblIds) (x : Loc) (n : Int) (k : OblId)
    (h : (n.toNat : Layer) ≤ L) :
    l{{ thCarriers i D ∗ Budget.unit D L nestDepth ∗ thKids i D ∗ ⌜k ∈ D⌝ ∗ oblKids k ∅ ∗
        flagTk x k ∗ isFlag x k (n.toNat : Layer) }}
      hl(v(&nest) #x #n) @ i
    l{{ RET hl_val(#()); thCarriers i (D.erase k) ∗ thKids i (D.erase k) ∗ Obl.discharged k }} := by
  generalize hm : n.toNat = m at h ⊢
  induction m generalizing L i D x n k with
  | zero =>
    lwp_start
    iintro ⟨HD, HB, HK, %hk, Hkk, Htk, #Hflag⟩ HΦ
    imod Budget.enter $$ HB with HGas
    unfold nest
    gas_pures
    rw [decide_eq_true (by omega : n ≤ 0)]
    gas_pures
    gas_unit HB : setDepth
    iapply Sig.glwp_mupd
    lwp_apply Flag.Budgeted.set_spec L i D x k _ (.thread i) D $$ [$HD $HB $HK $Hkk $Htk $Hflag]
      with ⟨HT, HD, HK, #Hd⟩
    · ipureintro
      exact hk
    imod Th.carriers_erase_discharged ⊤ i D k $$ HD Hd with HD
    imodintro
    iapply HΦ
    iframe HT HD HK Hd
  | succ m IH =>
    rw [show ((m + 1 : Nat) : Layer) = (m : Layer).succ from rfl] at h ⊢
    have hmL : (m : Layer) < L := Ordinal.lt_of_lt_of_le (Ordinal.lt_succ _) h
    lwp_start
    iintro ⟨HD, HB, HK, %hk, Hkk, Htk, #Hflag⟩ HΦ
    imod Budget.enter $$ HB with HGas
    unfold nest
    gas_pures
    -- The recursive call of the body is `nest` again, which `IH` names.
    rw [← nest.eq_1, decide_eq_false (by omega : ¬ n ≤ 0)]
    gas_pures
    gas_unit HB : initDepth
    lwp_apply Flag.Budgeted.init_thread_spec L i D (m : Layer) nestFlagDepth D $$ [$HD $HB $HK]
      with %y %k₀ ⟨HT, HD, %hk₀, HK, Hkk₀, HBk, Htk₀, #Hflag₀⟩
    -- The unit of the obligation `k₀` of the new flag: its gas until the fork, at the depth of
    -- the thread's, and the unit of the forked thread.
    imod Budget.pay (.seq (.call nestDepth) (.call nestForkDepth)) ⟨by depth_lt, by depth_lt⟩
      $$ HBk with HBk
    icases (Budget.paid_seq _ _).1 $$ HBk with ⟨HBk, HUk⟩
    ihave HBk := (Budget.paid_call _).1 $$ HBk
    ihave HUk := (Budget.paid_call _).1 $$ HUk
    imod Budget.enter $$ HBk with HGk
    gas_pures
    have hsub : ({k₀} : OblIds) ⊆ D.insert k₀ := fun z hz => by
      rw [Iris.Std.LawfulSet.mem_singleton] at hz
      exact OblIds.mem_insert.2 (.inl hz)
    have hmL' : (m : Layer) ≤ L := Ordinal.le_of_lt hmL
    gas_unit HU at (m : Layer)
    imod Budget.unit_fork_step hsub _ $$ HU with ⟨HF, Hmv⟩
    lwp_fork {k₀} $$ [Hkk₀ HUk Htk₀]
    · -- The forked thread: `n - 1`, then `nest y (n - 1)` by induction.
      iintro %j HTj HAj HKj HDj
      imod Budget.enter $$ HUk with HGj
      gas_step
      gas_unit HBj : nestDepth
      iapply Sig.glwp_mupd
      lwp_apply IH (m : Layer) j {k₀} y (n - 1) k₀ (by omega) Ordinal.le_rfl $$
        [$HDj $HBj $HKj $Hkk₀ $Htk₀ $Hflag₀] with ⟨-, -, HKj, -⟩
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
    gas_pures
    gas_unit HW : waitDepth
    lwp_apply Flag.Budgeted.wait_spec L i D y k₀ (m : Layer) hmL $$ [$HD $HW $Hflag₀] with
      ⟨HT, HD, -⟩
    gas_pures
    gas_unit HB : setDepth
    iapply Sig.glwp_mupd
    lwp_apply Flag.Budgeted.set_spec L i D x k _ (.thread i) D $$ [$HD $HB $HK $Hkk $Htk $Hflag]
      with ⟨HT, HD, HK, #Hd⟩
    · ipureintro
      exact hk
    imod Th.carriers_erase_discharged ⊤ i D k $$ HD Hd with HD
    imodintro
    iapply HΦ
    iframe HT HD HK Hd

/-- `nondet` returns `1` with the bill `D` of the thread and its children; it is paid by a unit of
`nondetDepth` for each obligation of the bill, in fuel of a layer `L` at or above `ω`, since the
layer of `nest` is the chosen `n`; `chooseNat` is not one of the fair choices of the signature. -/
theorem nondet_spec (L : Layer) (h : ω ≤ L) (i : ThreadId) (D : OblIds)
    (hi : ∀ f : S.Idx, (FairChoices.choice f).thread ≠ i) :
    l{{ thCarriers i D ∗ Budget.unit D L nondetDepth ∗ thKids i D }}
      hl(v(&nondet) #()) @ i
    l{{ RET v1; thCarriers i D ∗ thKids i D }} := by
  lwp_start
  iintro ⟨HD, HB, HK⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold nondet
  gas_pures
  gas_fuel HF1
  ihave Hpre := stepPre_nil i D $$ HD HF1
  lwp_apply glwp_chooseNat hi $$ [$Hpre] with %n ⟨HT, HD, -⟩
  have hnL : ((n : Int).toNat : Layer) < L :=
    Ordinal.lt_of_lt_of_le (Ordinal.ofNat_lt_omega _) h
  have hnL' : ((n : Int).toNat : Layer) ≤ L := Ordinal.le_of_lt hnL
  gas_pures
  gas_unit HB : initDepth
  -- The obligation `k` of the flag carries a unit of `nondetDepth`: its gas pays until the fork
  -- and, with the thread's, the forked `nest`.
  lwp_apply Flag.Budgeted.init_thread_spec L i D ((n : Int).toNat : Layer) nondetDepth D $$
    [$HD $HB $HK] with %x %k ⟨HT, HD, %hk, HK, Hkk, HBk, Htk, #Hflag⟩
  imod Budget.enter $$ HBk with HGk
  gas_pures
  have hsub : ({k} : OblIds) ⊆ D.insert k := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  gas_unit HU at ((n : Int).toNat : Layer)
  imod Budget.unit_fork hsub (d' := nestDepth) (by depth_lt) $$ HU with ⟨HF, Hmv, HUk⟩
  lwp_fork {k} $$ [Hkk HUk Htk]
  · -- The forked thread: `nest x n`.
    iintro %j HTj HAj HKj HDj
    iapply Sig.glwp_mupd
    lwp_apply nest_spec ((n : Int).toNat : Layer) j {k} x n k Ordinal.le_rfl $$
      [$HDj $HUk $HKj $Hkk $Htk $Hflag] with ⟨-, -, HKj, -⟩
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
  gas_pures
  gas_unit HW : waitDepth
  lwp_apply Flag.Budgeted.wait_spec L i D x k _ hnL $$ [$HD $HW $Hflag] with ⟨HT, HD, -⟩
  iapply HΦ
  iframe HT HD HK

end Specs

/-! ## The premise of the adequacy theorems -/

/-- The layer of the commitment of the main thread, above the layer `ω` of the funds of
`nondet`. -/
abbrev mainLayer : Layer := Ordinal.succ ω

section Main
variable {S : Sig}

/-- The premise of the main thread at the initial state, when it has no fair choice: its
commitment `kr` to return `1` is allocated as a finally at `mainLayer`, with a seed, which
guarantees that it returns `1`; from the finally the main thread pays the unit of `nondet` from the
seed, runs `nondet` and terminates with `1`. -/
theorem main_pre (hi : ∀ f : S.Idx, (FairChoices.choice f).thread ≠ 0) :
    threadExpr 0 [] hl(v(&nondet) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] rMain 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&nondet) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v1⌝) }}) := by
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ mainLayer 1 $$ [] HK HD with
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
  ihave Fkr := (Budget.seed_singleton kr _).2 $$ Fkr
  imod Budget.seed_unit (L := ω) (by layer_lt) nondetDepth $$ Fkr with HB
  imodintro
  iapply Sig.glwp_mupd
  iapply nondet_spec ω Ordinal.le_rfl 0 {kr} hi [] $$ [$HT $HD $HB $HK]
  iintro ⟨HT, -, HK⟩
  imod Sig.terminate_finally 0 ⊤ v1 kr 0 returnN $$ HT HA HK Hkr Hfr with ⟨-, Hdone⟩
  imodintro
  isplitl
  · iexact Hdone
  ipureintro
  rfl

end Main

/-! ## Adequacy -/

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

end Lantana.HeapLang.Examples.Nondet.Budgeted

end
