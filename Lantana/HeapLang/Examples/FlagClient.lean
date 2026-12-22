/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.FlagSpec
public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Standard

/-! # A client of the flag: one thread sets it, another waits for it

The flag is at the location `xLoc`, which holds `0` in the initial state; the writer (thread `0`)
sets it and the reader (thread `1`) waits for it, each with a commitment to return, stored as a
finally. Both threads are in the initial pool. The specifications, the resource `clientRes`, its
guarantee and the premise `pre` of the adequacy theorems are stated over any flag (`FlagSpec`),
so the client over the stable flag (`Lantana.HeapLang.Examples.FlagStableClient`) reuses them, as
it does the guarantee on the runs, `gClient_of_isBehavior`. At the flag of
`Lantana.HeapLang.Flag` they give `adequacy`, and safety follows from the same premise, once per
thread.

## Main statements
`writer_spec`, `reader_spec`, `pre`, `gClient_of_isBehavior`, `adequacy`, `safety_adequacy`,
`liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagClient
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The program -/

/-- The flag's location. -/
def xLoc : Loc := ⟨0⟩

/-- `λ _, let v := set xLoc; v`. -/
def writer : Val := hl_val(λ _, let v := v(&Flag.set) #xLoc; v)

/-- `λ _, let v := wait xLoc; v`. -/
def reader : Val := hl_val(λ _, let v := v(&Flag.wait) #xLoc; v)

/-- The unit value, which the writer returns. -/
abbrev vUnit : Val := hl_val(#())

/-- The value `1`, which the reader returns. -/
abbrev v1 : Val := hl_val(#1)

/-- The namespace of the threads' commitments to return. -/
abbrev returnN : Namespace := nroot.@"return"

/-- The initial pool: the writer (thread `0`) and the reader (thread `1`). -/
abbrev tp0 : ThreadPool Exp := [hl(v(&writer) #()), hl(v(&reader) #())]

/-- The initial state: the flag is `0`. -/
abbrev σ0 : State := ⟨Iris.Std.insert (M := HeapF) ∅ xLoc (some hl_val(#0))⟩

/-! ## The specifications -/

section Specs
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  (F : FlagSpec S flagTr tokenTr)

/-- The writer sets the flag, discharging its obligation `k`, and returns `()`; its steps are paid
by the bill `{k, kl}` of the thread, whose children they are, with the fuel `μ` of each at layer
`0`; `kl` stays a child of the thread. -/
theorem writer_spec : ∃ μ : Measure, ∀ (i : ThreadId) (k kl : OblId),
    l{{ thCarriers i {k, kl} ∗ ([∗set] g ∈ ({k, kl} : OblIds), Obl.fuel g 0 μ) ∗
        thKids i {k, kl} ∗ ⌜k ≠ kl⌝ ∗ oblKids k ∅ ∗ F.flagTk xLoc k ∗ F.isFlag xLoc k 0 }}
      hl(v(&writer) #()) @ i
    l{{ RET vUnit; thCarriers i {kl} ∗ thKids i {kl} }} := by
  obtain ⟨μs, hset⟩ := F.set_spec
  refine ⟨4 + μs, fun i k kl => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hne, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold writer
  lwp_pures
  lwp_apply hset i {k, kl} xLoc k 0 (.thread i) {k, kl} $$ [$HD $Hfs $HK $Hkk $HU $Hflag] with
    ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact OblIds.mem_insert.2 (.inl rfl)
  lwp_pures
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

/-- The reader waits for the flag and returns `1`; its steps are paid by its obligation `kl`, at
layer `1`, above the flag's. -/
theorem reader_spec : ∃ μ : Measure, ∀ (i : ThreadId) (k kl : OblId),
    l{{ thCarriers i {kl} ∗ Obl.fuel kl 1 μ ∗ F.isFlag xLoc k 0 }}
      hl(v(&reader) #()) @ i
    l{{ RET v1; thCarriers i {kl} }} := by
  obtain ⟨μw, hwait⟩ := F.wait_spec
  refine ⟨4 + μw, fun i k kl => ?_⟩
  lwp_start
  iintro ⟨HD, HF, #Hflag⟩ HΦ
  icases (Obl.fuel_add _ _ _ _).1 $$ HF with ⟨HF, Hfw⟩
  ihave HF := Obl.fuels_singleton kl _ _ $$ HF
  ihave Hfw := (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 1 μw)).2 $$ Hfw
  unfold reader
  lwp_pures
  rw [Ordinal.one_eq_succ_zero]
  lwp_apply hwait i {kl} xLoc k 0 $$ [$HD $Hfw $Hflag] with ⟨HT, HD, -⟩
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD

/-- The commitments of the writer (thread `0`) and the reader (thread `1`) to return, as
finallys, with the flag and its token, the threads' children and bills and the fuel of their
obligations. -/
def clientRes (μ₁ μ₂ : Measure) : S.iProp :=
  iprop(∃ k kl₁ kl₂ : OblId, ⌜k ≠ kl₁⌝ ∗ F.isFlag xLoc k 0 ∗ F.flagTk xLoc k ∗
    finallyI 0 returnN kl₁ 1 (exits vUnit @ 0) ∗ finallyI 0 returnN kl₂ 1 (exits v1 @ 1) ∗
    (thKids 0 {k, kl₁} ∗ thCarriers 0 {k, kl₁} ∗ oblKids k ∅ ∗ oblKids kl₁ ∅ ∗
      thKids 1 {kl₂} ∗ thCarriers 1 {kl₂} ∗ oblKids kl₂ ∅ ∗
      ([∗set] g ∈ ({k, kl₁} : OblIds), Obl.fuel g 0 μ₁) ∗ Obl.fuel kl₂ 1 μ₂))

end Specs

/-- The return values: `()` for the writer (thread `0`), `1` for the reader. -/
def ClientVal : ThreadId → Val → Prop
  | 0, v => v = vUnit
  | _, v => v = v1

/-- The postconditions of the threads. -/
abbrev clientPost {S : Sig} : ThreadId → Val → S.iProp := fun j v => iprop(⌜ClientVal j v⌝)

/-! ## The runs and the guarantee -/

/-- The flag is always `0` until `1`, or `1`; it is `0` until it is `1`; the writer returns
`()` and the reader returns `1`. -/
def rClient : TrProp (EventCfg Exp State Empty) :=
  Flag.isFlagTr xLoc ∧ₜ (pointsToTr xLoc hl_val(#0) Uₜ pointsToTr xLoc hl_val(#1)) ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 0 [] (.val vUnit)) ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 1 [] (.val v1))

/-- What the resources guarantee over a flag, from the guarantees of the flag and of its token;
the pure part, the obligations and the resources do not show. -/
def gClient (flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)) :
    TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∧ₜ flagTr xLoc ∧ₜ tokenTr xLoc ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 0 [] (.val vUnit)) ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 1 [] (.val v1)) ∧ₜ ⌜True⌝ₜ

theorem gClient_external_subset : gClient Flag.flagTrSpec Flag.tokenTrSpec ⊆ rClient := by
  intro τ ⟨_, hflag, hu, hf₁, hf₂, _⟩
  exact ⟨Flag.flagTrSpec_external_subset xLoc τ hflag, hu, hf₁, hf₂⟩

section Guarantee
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- Checked at the level above the handle's, the guarantees of the flag, of its token and of the
finallys. Instance search compares a numeral with a variable level only by `RankLe.zero`, at
`Rank.zero`, so the comparison of `0` with the handle's level is given. -/
theorem guar_clientRes (F : FlagSpec S flagTr tokenTr) (μ₁ μ₂ : Measure) :
    ⊢ clientRes F μ₁ μ₂ ⊨ₜ[Rank.succ F.level] gClient flagTr tokenTr := by
  haveI : RankLe (0 : Ordinal.{0}) F.level := ⟨Ordinal.zero_le _⟩
  unfold clientRes gClient
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## The premise of the adequacy theorems -/

section Premise
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- A thread `i` that has returned `v`, whose only child is its commitment `k` to return `v`,
stored as a finally, discharges `k` and terminates. -/
theorem terminate_finally {G : S.Know} (i : ThreadId) (E : NSet Name) (v : Val) (k : OblId)
    (s : Ordinal.{0}) (N : Namespace) (hN : ↑N ⊆ E := by solve_ndisj) :
    threadExpr i [] (ofVal v) ⊢@{S.iProp} thActive i -∗ thKids i {k} -∗ oblKids k ∅ -∗
      finallyI s N k 1 (exits v @ i) -∗ |={E}=>m[G] threadExpr i [] (ofVal v) ∗ Th.done i := by
  iintro HT HA HK Hk HF
  imod Level.finallyI_discharge_mupd (E := E) (.thread i) {k} (OblIds.mem_insert.2 (.inl rfl)) hN
    $$ HK Hk HF [HT] with ⟨HT, HK, -⟩
  · iexact HT
  rw [OblIds.erase_singleton]
  imod Th.terminate E i $$ HA HK with Hdone
  imodintro
  iframe HT Hdone

/-- The premise of the adequacy theorems at the initial configuration, over any flag: from the
initial resources, the flag and the commitments are allocated, their resource `clientRes`
guarantees `gClient`, and from it each thread runs its program and terminates with its value. -/
theorem pre (F : FlagSpec S flagTr tokenTr) :
    S.initRes σ0 tp0 ⊢ |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp),
      (P ⊨ₜ[s] gClient flagTr tokenTr) ∗ P ∗
        (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp0, LWP e @ j {{ lwp.liftTerm j clientPost }}) := by
  obtain ⟨μ₁, hw⟩ := writer_spec F
  obtain ⟨μ₂, hr⟩ := reader_spec F
  iintro ⟨⟨⟨HT0, HA0, HK0, HD0⟩, ⟨HT1, HA1, HK1, HD1⟩, -⟩, -, Hh⟩
  icases (BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)).1 $$ Hh with ⟨Hl, -⟩
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ 0 μ₁ $$ [] HK0 HD0 with
    ⟨%kl₁, -, HK0, HD0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %0 %returnN %code(exits vUnit @ 0) with U₁
  imod F.isFlag_init (E := ⊤) xLoc (.thread 0) _ _ 0 μ₁ $$ [] Hl HK0 HD0 with
    ⟨%k, %hk, HK0, HD0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod Level.finallyI_alloc (E := ⊤) (.thread 1) ∅ ∅ 1 μ₂ $$ [] HK1 HD1 with
    ⟨%kl₂, -, HK1, HD1, Hkl₂, Fkl₂, -, A₂⟩
  · iapply Par.le_thread
  imod A₂ $$ %⊤ %0 %returnN %code(exits v1 @ 1) with U₂
  have hne : k ≠ kl₁ := fun h => hk (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists Rank.succ F.level, clientRes F μ₁ μ₂
  isplitr
  · iapply guar_clientRes
  unfold clientRes
  isplitl [Htk U₁ U₂ HK0 HD0 Hk Hkl₁ HK1 HD1 Hkl₂ Fk Fkl₁ Fkl₂]
  · iexists k, kl₁, kl₂
    iframe Hflag Htk U₁ U₂ HK0 HD0 Hk Hkl₁ HK1 HD1 Hkl₂ Fkl₂
    isplitr
    · ipureintro
      exact hne
    iapply (OblIds.bigSepS_insert hk).2
    iframe Fk
    iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 0 μ₁)).2 $$ Fkl₁
  iintro ⟨%k, %kl₁, %kl₂, %hne, #Hflag, Htk, U₁, U₂, HK0, HD0, Hk, Hkl₁, HK1, HD1, Hkl₂, Fs,
    Fkl₂⟩
  imodintro
  isplitl [HT0 HA0 HK0 HD0 Hk Hkl₁ Htk U₁ Fs]
  · iapply Sig.glwp_mupd
    iapply hw 0 k kl₁ [] $$ [$HT0 $HD0 $Fs $HK0 $Hk $Htk $Hflag]
    · ipureintro
      exact hne
    iintro ⟨HT, -, HK⟩
    imod terminate_finally 0 ⊤ vUnit kl₁ 0 returnN $$ HT HA0 HK Hkl₁ U₁ with ⟨-, Hdone⟩
    imodintro
    isplitl
    · iexact Hdone
    ipureintro
    rfl
  isplitl
  · iapply Sig.glwp_mupd
    iapply hr 1 k kl₂ [] $$ [$HT1 $HD1 $Fkl₂ $Hflag]
    iintro ⟨HT, -⟩
    imod terminate_finally 1 ⊤ v1 kl₂ 0 returnN $$ HT HA1 HK1 Hkl₂ U₂ with ⟨-, Hdone⟩
    imodintro
    isplitl
    · iexact Hdone
    ipureintro
    rfl
  iempintro

end Premise

/-! ## A law of safety -/

/-- Safety of the thread `j` is monotone in the property of its value at `j`. -/
theorem safetyIris_mono {j : ThreadId} {Φ Ψ : ThreadId → Val → Prop}
    (h : ∀ v, Φ j v → Ψ j v) :
    (safetyIris j Φ : TrProp (EventCfg Exp State Empty)) ⊆ safetyIris j Ψ :=
  TrProp.always_mono fun _ hs => ⟨hs.1, fun e v he hv => h v (hs.2 e v he hv)⟩

/-! ## Adequacy -/

/-- Over any flag at the standard signature, in every fair behavior from the initial
configuration, the resources' guarantee holds. -/
theorem gClient_of_isBehavior {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : FlagSpec heapSig flagTr tokenTr) (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    gClient flagTr tokenTr τ :=
  Sig.plwp_adequacy_temporal (S := heapSig) (pre F)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, the flag is always `0` until `1`, or
`1`, the writer returns `()` and the reader returns `1`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ :=
  gClient_external_subset τ (gClient_of_isBehavior Flag.spec τ hbeh hfair hpos hinit)

/-- Safety for one thread `j`, for any property `Φ` implied by its return value. -/
theorem safety_of (j : ThreadId) (hj : j < tp0.length) (Φ : ThreadId → Val → Prop)
    (hΦ : ∀ v, ClientVal j v → Φ j v) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris j Φ τ :=
  safetyIris_mono hΦ τ (Sig.plwp_adequacy_temporal_safety (S := heapSig) j ClientVal
    (pre Flag.spec) hj ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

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

end Lantana.HeapLang.Examples.FlagClient

end
