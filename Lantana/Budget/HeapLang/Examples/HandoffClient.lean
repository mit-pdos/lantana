/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.HandoffClient
public import Lantana.Budget.HeapLang.Lib.FlagSpec
public import Lantana.Budget.HeapLang.Lib.Handoff

/-! # A client of the hand-off, paid by units

The example `Lantana.HeapLang.Examples.HandoffClient` with a unit of a depth in place of fuel of a
measure, over any flag `F` that meets the specifications paid by units (`FlagSpec.Budgeted F`).
`main` has the depth `mainDepth`, above those of the functions it calls and forks, and is paid by
a unit of it for each of its two obligations `kr` and `kc`, in fuel of a layer `L` above the
flag's `1`. The receiver's inbox `gj` and the task's container `g0` are new obligations of the
thread, each with its own gas of the depth of the body of `main` (`Budget.new_gas`); the fork
gives `gj` a unit of `receiveDepth` (`Budget.unit_fork`). The task is the claim of `Flag.set` that
the flag gives (`FlagSpec.Budgeted.set_known`), paid by units of the depth of `set` at layer `0`,
and is a task of the hand-off (`Task.isTask`); the flag's obligation pays its move into the
container with a seed from its unit. The commitments are made at `mainLayer`, each with a seed,
which funds `main` at the layer `2` (`mainRes`, `main_pre`). The program, the hand-off, the
properties of the runs and their guarantee, the initial configuration, the signature and the
statements of the closed theorems are the example's.

## Main statements
`mainDepth`, `isTask_set`, `main_spec` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.HandoffClient.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (v1)
open Lantana.HeapLang.Flag.Budgeted (initDepth setDepth waitDepth)
open Lantana.HeapLang.Handoff (isHandoff)
open Lantana.HeapLang.Handoff.Budgeted (sendDepth receiveDepth)
open Lantana.HeapLang.Task (isTask)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The depth of `main`, which forks `receive` and calls `init`, `send` and `wait`. -/
abbrev mainDepth : Depth := Depth.above [receiveDepth, initDepth, sendDepth, waitDepth]

/-! ## The task -/

section Task
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  {F : FlagSpec S flagTr tokenTr}

/-- The task `set x` below any layer `ℓ > 0`, from the flag's token, the flag and its obligation
`k` without children: the claim of `Flag.set` (`FB.set_known`) at layer `0`, its runs paid by
units of the depth of `set`, the thread's children framed and the obligation `k` among the
children `K'` of its parent. -/
theorem isTask_set (FB : FlagSpec.Budgeted F) (x : Loc) (k : OblId) (ℓf ℓ : Layer) (h : 0 < ℓ) :
    F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf ⊢ isTask S.known ℓ Flag.set hl_val(#x) {k} := by
  have hruns : F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf ⊢
      Task.Budgeted.knownRuns S.known 0 setDepth Flag.set hl_val(#x) {k} := by
    unfold Task.Budgeted.knownRuns Task.knownRuns
    iintro H %D %p %K'
    ihave Hs := FB.set_known 0 D x k ℓf p K'
    iapply Sig.known_consequence_triple (R := iprop(F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf))
      ?_ $$ H Hs
    intro G _ i
    iintro ⟨⟨Htk, Hkk, #Hflag⟩, HK, HD, HF, HP, %hK⟩
    ihave HF := (Budget.unit_fuel setDepth).2 $$ HF
    imodintro
    iframe HD HF HP Hkk Htk Hflag
    isplitr
    · ipureintro
      exact hK _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
    iintro %v ⟨-, HD, HP, -⟩
    imodintro
    iframe HK HD
    iapply Par.kids_congr _ $$ HP
    intro z
    simp only [OblIds.mem_erase, Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_singleton]
    grind
  exact hruns.trans (Task.isTask_intro h)

end Task

/-! ## The specification -/

section Spec
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)} (F : FlagSpec S flagTr tokenTr)

/-- `main` returns `1` and keeps the commitment `kc` to make a flag and a hand-off. It is paid by
a unit of `mainDepth` for each obligation of the bill `{kr, kc}` of the thread, whose children
they are, in fuel of a layer `L` above the flag's `1`; `kr` stays a child of the thread. The task
is made at what is known. -/
theorem main_spec (FB : FlagSpec.Budgeted F) (L : Layer) (h : 1 < L) (i : ThreadId)
    (kr kc : OblId) :
    l{{ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} L mainDepth ∗ thKids i {kr, kc} ∗
        ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI (Rank.succ F.level) flagN kc 1 (flagAndHandoff F) }}
      hl(v(&main) #()) @ S.known ; i ; ⊤
    l{{ RET v1; thCarriers i {kr} ∗ thKids i {kr} }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hne, Hkc, Hfc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_pures
  gas_fuel HF
  lwp_alloc b with Hb
  gas_pures
  imod Budget.new_gas ⊤ (.thread i) {kr, kc} {kr, kc} 0
    (Depth.inner [receiveDepth, initDepth, sendDepth, waitDepth]) $$ [] HK HD with
    ⟨%gj, %hgj, HK, HD, Kgj, Agj, -, HGj, #Wgj⟩
  · iapply Par.le_thread
  ieval (rewrite [← Qp.half_add_half 1]) at Hb
  icases Hb with ⟨Hb, Hb0⟩
  imod Handoff.isHandoff_initialize b 1 gj $$ Hb0 Kgj Wgj with ⟨%γ, #Hh, Gv⟩
  have hsub : ({gj} : OblIds) ⊆ ({kr, kc} : OblIds).insert gj := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  gas_unit HU at 0
  imod Budget.unit_fork hsub (d' := receiveDepth) (by depth_lt) $$ HU with ⟨HF, Hmv, HUj⟩
  lwp_fork {gj} $$ [Agj HUj Gv]
  · iintro %j HTj HAj HKj HDj
    iapply Sig.glwp_mupd
    lwp_apply Handoff.Budgeted.receive_spec 0 j b gj γ 1 $$ [$HKj $HDj $HUj $Agj $Gv $Hh] with
      %v ⟨-, HKj, -⟩
    imod Th.terminate ⊤ j $$ HAj HKj with Hdone
    imodintro
    iapply lwp.liftTerm_of_done $$ Hdone
  have hfork : ∀ z, z ∈ ({kr, kc} : OblIds).insert gj \ {gj} ↔ z ∈ ({kr, kc} : OblIds) := by
    intro z
    simp only [Iris.Std.LawfulSet.mem_diff, OblIds.mem_insert, OblIds.mem_pair,
      Iris.Std.LawfulSet.mem_singleton] at hgj ⊢
    grind
  ihave HD := Th.carriers_congr hfork $$ HD
  ihave HK := Par.kids_congr hfork $$ HK
  iclear HGj
  gas_pures
  imod Budget.new_gas ⊤ (.thread i) {kr, kc} {kr, kc} 1
    (Depth.inner [receiveDepth, initDepth, sendDepth, waitDepth]) $$ [] HK HD with
    ⟨%g0, %hg0, HK, HD, Kg0, Ag0, -, HG0, #Wg0⟩
  · iapply Par.le_thread
  ihave Hle := Par.le_obl (ℓq := 1) g0 (Ordinal.le_refl _) $$ Wg0
  gas_unit HB : initDepth at 0
  lwp_apply FB.init_spec 0 i (({kr, kc} : OblIds).insert g0) 1 0 (.obl g0) ∅ ∅ $$
    [$HD $HB $Hle $Kg0] with %x %k ⟨HT, HD, -, Kg0, -, Hkk, HUk, Htk, #Hflag⟩
  imod Level.finallyI_discharge_mupd (E := ⊤) (.thread i) (({kr, kc} : OblIds).insert g0)
    (by simp) $$ HK Hkc Hfc [] with ⟨-, HK, #Hdc⟩
  · isplitl
    · iexists x, k, 1
      iexact Hflag
    iexists b, γ, 1
    iexact Hh
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HD Hdc with HD
  have hkc : ∀ z, z ∈ (({kr, kc} : OblIds).insert g0).erase kc ↔
      z ∈ ({kr} : OblIds).insert g0 := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_insert, OblIds.mem_pair,
      Iris.Std.LawfulSet.mem_singleton] at hg0 ⊢
    grind
  have hkr : ({kr} : OblIds) ⊆ {kr, kc} := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  have hg0r : g0 ∉ ({kr} : OblIds) := fun h => hg0 (hkr _ h)
  ihave HD := Th.carriers_congr hkc $$ HD
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HGas := Budget.gas_subset _ _ hkr $$ HGas
  gas_pures
  ihave Kg0 := Par.kids_congr (K' := {k}) (fun z => by simp) $$ Kg0
  imod Budget.pay (.steps 1) trivial $$ HUk with HSk
  ihave HSk := (Budget.paid_steps_one).1 $$ HSk
  ihave Htask := isTask_set FB x k 1 1 Ordinal.zero_lt_one $$ [$Htk $Hkk $Hflag]
  gas_unit HB : sendDepth at 0
  lwp_apply Handoff.Budgeted.send_spec 0 S.known i (({kr} : OblIds).insert g0) b Flag.set
    hl_val(#x) (.obl g0) {k} {k} γ 1 $$ [$HD $HB $Kg0 $HSk $Hb $Htask $Hh] with ⟨HT, HD, Kg0⟩
  · ipureintro
    exact fun _ h => h
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 (OblIds.mem_insert.2 (.inl rfl)) $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HD D0 with HD
  have hg0e : ∀ z, z ∈ (({kr} : OblIds).insert g0).erase g0 ↔ z ∈ ({kr} : OblIds) := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton] at hg0r ⊢
    grind
  ihave HD := Th.carriers_congr hg0e $$ HD
  ihave HK := Par.kids_congr hg0e $$ HK
  iclear HG0
  gas_pures
  gas_unit HW : waitDepth
  lwp_apply FB.wait_spec L i {kr} x k 1 h $$ [$HD $HW $Hflag] with ⟨HT, HD, -⟩
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK

end Spec

end Lantana.HeapLang.Examples.HandoffClient.Budgeted

end
