/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagClient
public import Lantana.Budget.HeapLang.Lib.FlagSpec

/-! # A client of the flag, paid by units

The client `Lantana.HeapLang.Examples.FlagClient` with a unit of a depth in place of fuel of a
measure. The writer and the reader have the depths `writerDepth` and `readerDepth`, above those of
`Flag.set` and `Flag.wait`, and each is paid by a unit of its depth for each obligation of the
bill of its thread, in fuel of a layer `L`, above the flag's for the reader. They are stated over
any flag that meets the specifications paid by units (`FlagSpec.Budgeted`), so the client over the
stable flag (`Lantana.HeapLang.Examples.FlagStableClient.Budgeted`) reuses them, as it does the
guarantee on the runs, `gClient_of_isBehavior`. The obligations are made with seeds: the flag's
and the writer's commitment at `flagLayer`, which fund the writer at the layer `0`, and the
reader's commitment at `readerLayer`, which funds the reader at the layer `2`, above the flag
(`clientRes`, `pre`). The program, the properties of the runs, the initial configuration and the
statements of the closed theorems are the client's.

## Main statements
`writerDepth`, `readerDepth`, `writer_spec`, `reader_spec`, `flagLayer`, `readerLayer`,
`clientRes`, `guar_clientRes`, `pre`, `gClient_of_isBehavior`, `adequacy`, `safety_of`,
`safety_adequacy`, `liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagClient.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (v1)
open Lantana.HeapLang.Flag.Budgeted (setDepth waitDepth)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The depth of the writer, which calls `Flag.set`. -/
abbrev writerDepth : Depth := Depth.above [setDepth]

/-- The depth of the reader, which calls `Flag.wait`. -/
abbrev readerDepth : Depth := Depth.above [waitDepth]

/-! ## The specifications -/

section Specs
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  {F : FlagSpec S flagTr tokenTr} (FB : FlagSpec.Budgeted F)

include FB in
/-- The writer sets the flag, discharging its obligation `k`, and returns `()`; it is paid by a
unit of `writerDepth` for each obligation of the bill `{k, kl}` of the thread, whose children
they are, in fuel of any layer `L`; `kl` stays a child of the thread. -/
theorem writer_spec (L : Layer) (i : ThreadId) (k kl : OblId) (ℓ : Layer) :
    l{{ thCarriers i {k, kl} ∗ Budget.unit {k, kl} L writerDepth ∗ thKids i {k, kl} ∗ ⌜k ≠ kl⌝ ∗
        oblKids k ∅ ∗ F.flagTk xLoc k ∗ F.isFlag xLoc k ℓ }}
      hl(v(&writer) #()) @ i
    l{{ RET vUnit; thCarriers i {kl} ∗ thKids i {kl} }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hne, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold writer
  gas_pures
  gas_unit HB : setDepth
  lwp_apply FB.set_spec L i {k, kl} xLoc k ℓ (.thread i) {k, kl} $$
    [$HD $HB $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  gas_pures
  lwp_value
  imod Th.carriers_erase_discharged ⊤ i _ k $$ HD Hd with HD
  have hD : ∀ z, z ∈ ({k, kl} : OblIds).erase k ↔ z ∈ ({kl} : OblIds) := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_pair, Iris.Std.LawfulSet.mem_singleton]
    grind
  imodintro
  iapply HΦ
  iframe HT
  isplitl [HD]
  · iapply Th.carriers_congr hD $$ HD
  iapply Par.kids_congr hD $$ HK

include FB in
/-- The reader waits for the flag and returns `1`; it is paid by a unit of `readerDepth` for its
obligation `kl`, in fuel of a layer `L` above the flag's `ℓ`. -/
theorem reader_spec (L : Layer) (i : ThreadId) (k kl : OblId) (ℓ : Layer) (h : ℓ < L) :
    l{{ thCarriers i {kl} ∗ Budget.unit {kl} L readerDepth ∗ F.isFlag xLoc k ℓ }}
      hl(v(&reader) #()) @ i
    l{{ RET v1; thCarriers i {kl} }} := by
  lwp_start
  iintro ⟨HD, HB, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold reader
  gas_pures
  gas_unit HB : waitDepth
  lwp_apply FB.wait_spec L i {kl} xLoc k ℓ h $$ [$HD $HB $Hflag] with ⟨HT, HD, -⟩
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD

end Specs

/-! ## The resource -/

/-- The layer of the flag and of the writer's commitment, whose seeds fund the writer at the
layer `0`. -/
abbrev flagLayer : Layer := 1

/-- The layer of the reader's commitment, whose seed funds the reader at the layer `2`, above the
flag. -/
abbrev readerLayer : Layer := 3

section Resource
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- The commitments of the writer (thread `0`) and the reader (thread `1`) to return, as
finallys, with the flag and its token, the threads' children and bills and the seeds of their
obligations. -/
def clientRes (F : FlagSpec S flagTr tokenTr) : S.iProp :=
  iprop(∃ k kl₁ kl₂ : OblId, ⌜k ≠ kl₁⌝ ∗ F.isFlag xLoc k flagLayer ∗ F.flagTk xLoc k ∗
    finallyI 0 returnN kl₁ 1 (exits vUnit @ 0) ∗ finallyI 0 returnN kl₂ 1 (exits v1 @ 1) ∗
    (thKids 0 {k, kl₁} ∗ thCarriers 0 {k, kl₁} ∗ oblKids k ∅ ∗ oblKids kl₁ ∅ ∗
      thKids 1 {kl₂} ∗ thCarriers 1 {kl₂} ∗ oblKids kl₂ ∅ ∗
      Budget.seed {k, kl₁} flagLayer ∗ Budget.seed {kl₂} readerLayer))

/-- Checked at the level above the handle's, the guarantees of the flag, of its token and of the
finallys. -/
theorem guar_clientRes (F : FlagSpec S flagTr tokenTr) :
    ⊢ clientRes F ⊨ₜ[Rank.succ F.level] gClient flagTr tokenTr := by
  unfold clientRes gClient
  exact IntoGuarAt.into_guar

end Resource

/-! ## The premise of the adequacy theorems -/

section Premise
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  {F : FlagSpec S flagTr tokenTr}

/-- The premise of the adequacy theorems at the initial configuration, over any flag that meets
the specifications paid by units: from the initial resources, the flag and the commitments are
allocated, each obligation with a seed; their resource `clientRes` guarantees `gClient`, and from
it each thread pays its unit from the seeds of its obligations, runs its program and terminates
with its value. -/
theorem pre (FB : FlagSpec.Budgeted F) :
    S.initRes σ0 tp0 ⊢ |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp),
      (P ⊨ₜ[s] gClient flagTr tokenTr) ∗ P ∗
        (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp0, LWP e @ j {{ lwp.liftTerm j clientPost }}) := by
  iintro ⟨⟨⟨HT0, HA0, HK0, HD0⟩, ⟨HT1, HA1, HK1, HD1⟩, -⟩, -, Hh⟩
  icases (BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)).1 $$ Hh with ⟨Hl, -⟩
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ flagLayer 1 $$ [] HK0 HD0 with
    ⟨%kl₁, -, HK0, HD0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %0 %returnN %code(exits vUnit @ 0) with U₁
  imod F.isFlag_init (E := ⊤) xLoc (.thread 0) _ _ flagLayer 1 $$ [] Hl HK0 HD0 with
    ⟨%k, %hk, HK0, HD0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod Level.finallyI_alloc (E := ⊤) (.thread 1) ∅ ∅ readerLayer 1 $$ [] HK1 HD1 with
    ⟨%kl₂, -, HK1, HD1, Hkl₂, Fkl₂, -, A₂⟩
  · iapply Par.le_thread
  imod A₂ $$ %⊤ %0 %returnN %code(exits v1 @ 1) with U₂
  have hne : k ≠ kl₁ := fun h => hk (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists Rank.succ F.level, clientRes F
  isplitr
  · iapply guar_clientRes
  unfold clientRes
  isplitl [Htk U₁ U₂ HK0 HD0 Hk Hkl₁ HK1 HD1 Hkl₂ Fk Fkl₁ Fkl₂]
  · iexists k, kl₁, kl₂
    iframe Hflag Htk U₁ U₂ HK0 HD0 Hk Hkl₁ HK1 HD1 Hkl₂
    isplitr
    · ipureintro
      exact hne
    isplitl [Fk Fkl₁]
    · iapply (Budget.seed_pair hne _).2
      iframe Fk Fkl₁
    iapply (Budget.seed_singleton kl₂ _).2 $$ Fkl₂
  iintro ⟨%k, %kl₁, %kl₂, %hne, #Hflag, Htk, U₁, U₂, HK0, HD0, Hk, Hkl₁, HK1, HD1, Hkl₂, Fs,
    Fkl₂⟩
  imod Budget.seed_unit (L := 0) (by layer_lt) writerDepth $$ Fs with HB₁
  imod Budget.seed_unit (L := 2) (by layer_lt) readerDepth $$ Fkl₂ with HB₂
  imodintro
  isplitl [HT0 HA0 HK0 HD0 Hk Hkl₁ Htk U₁ HB₁]
  · iapply Sig.glwp_mupd
    iapply writer_spec FB 0 0 k kl₁ flagLayer [] $$ [$HT0 $HD0 $HB₁ $HK0 $Hk $Htk $Hflag]
    · ipureintro
      exact hne
    iintro ⟨HT, -, HK⟩
    imod Sig.terminate_finally 0 ⊤ vUnit kl₁ 0 returnN $$ HT HA0 HK Hkl₁ U₁ with ⟨-, Hdone⟩
    imodintro
    isplitl
    · iexact Hdone
    ipureintro
    rfl
  isplitl
  · iapply Sig.glwp_mupd
    iapply reader_spec FB 2 1 k kl₂ flagLayer (by layer_lt) [] $$ [$HT1 $HD1 $HB₂ $Hflag]
    iintro ⟨HT, -⟩
    imod Sig.terminate_finally 1 ⊤ v1 kl₂ 0 returnN $$ HT HA1 HK1 Hkl₂ U₂ with ⟨-, Hdone⟩
    imodintro
    isplitl
    · iexact Hdone
    ipureintro
    rfl
  iempintro

end Premise

/-! ## Adequacy -/

/-- Over any flag at the standard signature that meets the specifications paid by units, in every
fair behavior from the initial configuration, the resources' guarantee holds. -/
theorem gClient_of_isBehavior {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    {F : FlagSpec heapSig flagTr tokenTr} (FB : FlagSpec.Budgeted F)
    (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    gClient flagTr tokenTr τ :=
  Sig.plwp_adequacy_temporal (S := heapSig) (pre FB)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, the flag is always `0` until `1`, or
`1`, the writer returns `()` and the reader returns `1`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ :=
  gClient_external_subset τ (gClient_of_isBehavior Flag.Budgeted.spec τ hbeh hfair hpos hinit)

/-- Safety for one thread `j`, for any property `Φ` implied by its return value. -/
theorem safety_of (j : ThreadId) (hj : j < tp0.length) (Φ : ThreadId → Val → Prop)
    (hΦ : ∀ v, ClientVal j v → Φ j v) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris j Φ τ :=
  safetyIris_mono hΦ τ (Sig.plwp_adequacy_temporal_safety (S := heapSig) j ClientVal
    (pre Flag.Budgeted.spec) hj ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- Safety: in every fair behavior from the initial configuration, no thread is ever stuck, and
once the writer (resp. the reader) has returned, its value is `()` (resp. `1`). -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = vUnit) τ ∧ safetyIris 1 (fun _ v => v = v1) τ :=
  ⟨safety_of 0 (by decide) _ (fun _ h => h) τ hbeh hfair hpos hinit,
    safety_of 1 (by decide) _ (fun _ h => h) τ hbeh hfair hpos hinit⟩

/-- Liveness and safety together, on the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ ∧ (safetyIris 0 (fun _ v => v = vUnit) τ ∧ safetyIris 1 (fun _ v => v = v1) τ) :=
  ⟨adequacy τ hbeh hfair hpos hinit, safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.FlagClient.Budgeted

end
