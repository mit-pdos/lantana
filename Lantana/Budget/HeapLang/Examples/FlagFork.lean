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
step and a unit of the depth of `set` (`Budget.unit_fork`). The program, the commitments, their
guarantee, the initial configuration and the closed statements are the example's.

## Main statements
`mainDepth`, `main_spec` -/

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

end Spec

end Lantana.HeapLang.Examples.FlagFork.Budgeted

end
