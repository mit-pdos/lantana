/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagSpec
public import Lantana.HeapLang.Examples.World

/-! # A client of the flag: one thread sets it, another waits for it

The flag is at a fixed location `xLoc`, which holds `0` in the initial state; the writer
(thread `0`) sets it and the reader (thread `1`) waits for it, each with a commitment to return.
The specifications, the resources `clientRes` and their guarantee are stated over any flag
(`FlagSpec`), so the client over the stable flag (`FlagStableClient`) reuses them; so does the
end-to-end proof `gClient_of_isBehavior`. At the flag of `Flag` it gives `adequacy`, and
`safety_adequacy` follows from `lwp_adequacy_safety`, once per thread. See
`docs/paper-correspondence.md`, §6. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagClient

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (isFlagTr pointsToTr v0 v1)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- The flag's location, fixed. -/
def xLoc : Loc := ⟨0⟩

/-- The flag. -/
def xVal : Val := hl_val(#xLoc)

/-- `λ _, let v := set xVal; v`. -/
def writer : Val := hl_val(λ _, let v := v(&Flag.set) v(&xVal); v)

/-- `λ _, let v := wait xVal; v`. -/
def reader : Val := hl_val(λ _, let v := v(&Flag.wait) v(&xVal); v)

/-- The unit value. -/
def vUnit : Val := hl_val(#())

/-- The namespace of the threads' commitments to return. -/
def returnN : Namespace := nroot.@"return"

/-! ## The specifications -/

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  (F : FlagSpec GF flagTr tokenTr)

/-- The writer sets the flag, discharging its obligation `k`, and returns. -/
theorem writer_spec : ∃ μ : Measure, ∀ (i : ThreadId) (k kl : OblId),
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&writer) #()) ∗ thActive i ∗ thKids i {k, kl} ∗
          thCarriers i {k, kl} ∗ ([∗set] g ∈ ({k, kl} : OblIds), Obl.fuel g 0 μ) ∗ ⌜k ≠ kl⌝ ∗
          oblKids k ∅ ∗ oblKids kl ∅ ∗ F.flagTk xLoc k ∗
            finallyI returnN kl 1 (exits vUnit @ i) ∗
          F.isFlag xLoc k 0 }}}
        hl(v(&writer) #()) @ i
      l{{{ RET vUnit; threadExpr i [] hl(#()) ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) vUnit }}} := by
  obtain ⟨μs, hfs⟩ := F.set_thread_spec
  refine ⟨4 + μs, fun i k kl => ?_⟩
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hk, Hkl, Htk, HFl, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold writer xVal
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #xLoc) HT
  iapply hfs i xLoc {k, kl} k 0 _ $$ [HT HK HG Hfs Hk Htk]
  · iframe
    isplitl
    · ipureintro
      simp
    · iexact Hflag
  iintro ⟨HT, HK, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  have hdiff : ∀ z, z ∈ ({k, kl} : OblIds).erase k ↔ z ∈ ({kl} : OblIds) := by
    intro z
    simp
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HF := Obl.fuels_subset _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HF
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  rw [show (hl(#()) : Exp) = .val vUnit from rfl]
  iapply lwp_value_mupd'.mpr
  imod threadExpr_terminate_finally i ⊤ vUnit kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial

/-- The reader waits for the flag and returns `1`; its obligation is at layer `1`, above the
flag's. -/
theorem reader_spec : ∃ μ : Measure, ∀ (i : ThreadId) (k kl : OblId),
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&reader) #()) ∗ thActive i ∗ thKids i {kl} ∗
          thCarriers i {kl} ∗ Obl.fuel kl 1 μ ∗ oblKids kl ∅ ∗
            finallyI returnN kl 1 (exits v1 @ i) ∗
          F.isFlag xLoc k 0 }}}
        hl(v(&reader) #()) @ i
      l{{{ RET v1; threadExpr i [] hl(#1) ∗ lwp.liftTerm i (fun _ _ => iprop(True)) v1 }}} := by
  obtain ⟨μw, hfw⟩ := F.wait_spec
  refine ⟨10 + μw, fun i k kl => ?_⟩
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, Hkl, HFl, #Hflag⟩ HΦ
  icases (Obl.fuel_add _ _ _ _).mp $$ HF with ⟨HF, Hfw⟩
  ihave HF : Obl.fuels {kl} 10 $$ [HF]
  · unfold Obl.fuels
    iapply BigSepS.bigSepS_singleton.mpr
    iexists _
    iexact HF
  unfold reader xVal
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #xLoc) HT
  ihave Hfw := (Obl.fuel_layer_eq kl μw Ordinals.Ordinal.one_eq_succ_zero).mp $$ Hfw
  iapply hfw i xLoc {kl} k 0 _ $$ [HT HG Hfw]
  · iframe HT HG
    isplitl [Hfw]
    · iapply BigSepS.bigSepS_singleton.mpr
      iexact Hfw
    · iexact Hflag
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  iapply lwp_value_mupd'.mpr
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial

/-- The commitments of the writer (thread `0`) and the reader (thread `1`), and their resources. -/
def clientRes (μ₁ μ₂ : Measure) : IProp GF :=
  iprop(∃ k kl₁ kl₂ : OblId, ⌜k ≠ kl₁⌝ ∗ F.isFlag xLoc k 0 ∗ F.flagTk xLoc k ∗
    finallyI returnN kl₁ 1 (exits vUnit @ 0) ∗ finallyI returnN kl₂ 1 (exits v1 @ 1) ∗
    (thKids 0 {k, kl₁} ∗ thCarriers 0 {k, kl₁} ∗ oblKids k ∅ ∗ oblKids kl₁ ∅ ∗
      thKids 1 {kl₂} ∗ thCarriers 1 {kl₂} ∗ oblKids kl₂ ∅ ∗
      ([∗set] g ∈ ({k, kl₁} : OblIds), Obl.fuel g 0 μ₁) ∗ Obl.fuel kl₂ 1 μ₂))

instance clientRes_hasRank (μ₁ μ₂ : Measure) :
    HasRank (clientRes F μ₁ μ₂) (Rank.succ F.rank) := by
  unfold clientRes; exact HasRank.mono RankLe.le

/-- The return values: `()` for the writer (thread `0`), `1` for the reader. -/
def ClientVal : ThreadId → Val → Prop
  | 0, v => v = vUnit
  | _, v => v = v1

/-- The postconditions of the threads. -/
abbrev clientPost : ThreadId → Val → IProp GF := fun j v => iprop(⌜ClientVal j v⌝)

/-- From the threads' tokens, the flag's location and the threads' running handles, empty sets
of children and empty bills: the flag, the commitments, and the `lWP`s from them. -/
theorem pre :
    (threadExpr 0 [] hl(v(&writer) #()) : IProp GF) ⊢ threadExpr 1 [] hl(v(&reader) #()) -∗
      xLoc ↦ some v0 -∗ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗ thActive 1 -∗
      thKids 1 ∅ -∗ thCarriers 1 ∅ -∗
      |={⊤}=>m ∃ μ₁ μ₂ : Measure, clientRes F μ₁ μ₂ ∗
        (clientRes F μ₁ μ₂ -∗ |={⊤}=>m
          lWP hl(v(&writer) #()) @ 0; ⊤ {{ lwp.liftTerm 0 clientPost }} ∗
          lWP hl(v(&reader) #()) @ 1; ⊤ {{ lwp.liftTerm 1 clientPost }}) := by
  obtain ⟨μ₁, hw⟩ := writer_spec F
  obtain ⟨μ₂, hr⟩ := reader_spec F
  iintro HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1
  imod F.isFlag_init ⊤ xLoc (.thread 0) ∅ ∅ 0 μ₁ $$ [] Hl HG0 HB0 with
    ⟨%k, -, HG0, HB0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod untilI_alloc (E := ⊤) (.thread 0) _ _ 0 μ₁ $$ [] HG0 HB0 with
    ⟨%kl₁, %hkl₁, HG0, HB0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %returnN %iprop(True) %(exits vUnit @ 0) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance [] with U₁
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread 1) ∅ ∅ 1 μ₂ $$ [] HG1 HB1 with
    ⟨%kl₂, -, HG1, HB1, Hkl₂, Fkl₂, -, A₂⟩
  · iapply Par.le_thread
  imod A₂ $$ %⊤ %returnN %iprop(True) %(exits v1 @ 1) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance [] with U₂
  · ipureintro
    trivial
  have hne : k ≠ kl₁ := by
    rintro rfl
    exact hkl₁ Std.ExtTreeSet.mem_insert_self
  have h0 : ∀ z, z ∈ ((∅ : OblIds).insert k).insert kl₁ ↔ z ∈ ({k, kl₁} : OblIds) := by
    intro z
    simp
    grind
  have h1 : ∀ z, z ∈ (∅ : OblIds).insert kl₂ ↔ z ∈ ({kl₂} : OblIds) := by
    intro z
    simp
  imodintro
  iexists μ₁, μ₂
  isplitl [Htk U₁ U₂ HG0 HB0 Hk Hkl₁ HG1 HB1 Hkl₂ Fk Fkl₁ Fkl₂]
  · unfold clientRes finallyI
    iexists k, kl₁, kl₂
    isplitr
    · ipureintro
      exact hne
    isplitr
    · iexact Hflag
    iframe Htk U₁ U₂ Hk Hkl₁ Hkl₂ Fkl₂
    isplitl [HG0]
    · iapply Par.kids_congr h0 $$ HG0
    isplitl [HB0]
    · iapply Th.carriers_congr h0 $$ HB0
    isplitl [HG1]
    · iapply Par.kids_congr h1 $$ HG1
    isplitl [HB1]
    · iapply Th.carriers_congr h1 $$ HB1
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold clientRes
  icases HP with
    ⟨%k, %kl₁, %kl₂, %hne, #Hflag, Htk, HF₁, HF₂, HG0, HB0, Hk, Hkl₁, HG1, HB1, Hkl₂, Fs, Fkl₂⟩
  imodintro
  isplitl [HT0 HA0 HG0 HB0 Hk Hkl₁ Htk HF₁ Fs]
  · iapply hw 0 k kl₁ $$ [HT0 HA0 HG0 HB0 Fs Hk Hkl₁ Htk HF₁]
    · iframe
      isplitl
      · ipureintro
        exact hne
      · iexact Hflag
    iintro ⟨-, Hd⟩
    unfold lwp.liftTerm
    icases Hd with ⟨Hd, -⟩
    iframe Hd
    ipureintro
    rfl
  · iapply hr 1 k kl₂ $$ [HT1 HA1 HG1 HB1 Fkl₂ Hkl₂ HF₂]
    · iframe
      iexact Hflag
    iintro ⟨-, Hd⟩
    unfold lwp.liftTerm
    icases Hd with ⟨Hd, -⟩
    iframe Hd
    ipureintro
    rfl

end Specs

/-! ## Traces and the guarantee -/

section Guarantee

/-- The flag is `0` until it is `1`, and then `1`; it is `0` until it is `1`; the writer
returns `()` and the reader returns `1`. -/
def rClient : TrProp (EventCfg Exp State Empty) :=
  isFlagTr xLoc ∧ₜ (pointsToTr xLoc v0 Uₜ pointsToTr xLoc v1) ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 0 [] (.val vUnit)) ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 1 [] (.val v1))

/-- What the resources guarantee over a flag that guarantees `flagTr` and whose token guarantees
`tokenTr`: nothing for the pure and ghost parts; the names do not show. -/
def gClient (flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)) :
    TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∧ₜ flagTr xLoc ∧ₜ tokenTr xLoc ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 0 [] (.val vUnit)) ∧ₜ
    ◇ₜ TrProp.state (ThreadExprSat 1 [] (.val v1)) ∧ₜ ⌜True⌝ₜ

theorem gClient_external_subset : gClient Flag.flagTrSpec Flag.tokenTrSpec ⊆ rClient := by
  intro τ ⟨_, hflag, hu, hf₁, hf₂, _⟩
  exact ⟨Flag.flagTrSpec_external_subset xLoc τ hflag, hu, hf₁, hf₂⟩

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

theorem guar_clientRes (F : FlagSpec GF flagTr tokenTr) (μ₁ μ₂ : Measure) :
    ⊢@{IProp GF} clientRes F μ₁ μ₂ ⊨ₜ gClient flagTr tokenTr := by
  unfold clientRes gClient
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- The initial pool: the writer (thread `0`) and the reader (thread `1`). -/
abbrev tp0 : ThreadPool Exp := [hl(v(&writer) #()), hl(v(&reader) #())]

/-- The initial state: the flag is `0`. -/
abbrev σ0 : State := ⟨Iris.Std.insert (M := HeapF) ∅ xLoc (some v0)⟩

/-- The initial resources of the threads over the flag `F`, and their `lWP`s (the common part
of the adequacy proofs). -/
theorem init {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      FlagSpec ExGF flagTr tokenTr)
    {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [TemporalGS Exp State Empty ExGF]
    [FairChoices Idx] (hs : HeapStateGS ExGF) :
    letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
    bigSepM (M := HeapF) (fun l v => l ↦ v) σ0.heap ∗
      ([∗list] j ↦ e ∈ tp0, threadExpr j [] e) ⊢
      ([∗list] j ∈ List.range tp0.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m ∃ μ₁ μ₂ : Measure, clientRes F μ₁ μ₂ ∗
        (clientRes F μ₁ μ₂ -∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp0, lWP e @ j; ⊤ {{ lwp.liftTerm j clientPost }}) := by
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  iintro ⟨Hl, HT⟩ HG
  rw [show List.range (List.length tp0) = [0, 1] from rfl]
  icases BigSepL.bigSepL_cons.mp $$ HG with ⟨⟨HA0, HG0, HB0⟩, HG⟩
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA1, HG1, HB1⟩
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨HT0, HT⟩
  ihave HT1 := BigSepL.bigSepL_singleton.mp $$ HT
  icases (BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)).mp $$ Hl with ⟨Hl, -⟩
  imod pre F $$ HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1 with ⟨%μ₁, %μ₂, HP, Hwp⟩
  imodintro
  iexists μ₁, μ₂
  iframe HP
  iintro HP
  imod Hwp $$ HP with ⟨W0, W1⟩
  imodintro
  iapply BigSepL.bigSepL_cons.mpr
  iframe W0
  iapply BigSepL.bigSepL_singleton.mpr
  iexact W1

/-- Over any flag, in every fair behavior from the initial configuration, the resources'
guarantee holds. -/
theorem gClient_of_isBehavior {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      FlagSpec ExGF flagTr tokenTr)
    (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    gClient flagTr tokenTr τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 _ _ (TrProp.subset_refl _) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, Hl, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), clientPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init F hs $$ [Hl HT] HG with ⟨%μ₁, %μ₂, HP, Hwp⟩
  · iframe
  imodintro
  iexists _, ⟨clientRes F μ₁ μ₂, HasRank.fits⟩
  isplitr
  · iapply guar_clientRes
  iframe

/-- In every fair behavior from the initial configuration, the flag is `0` until it is `1`, and
then `1`, the writer returns `()` and the reader returns `1`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ :=
  gClient_external_subset τ (gClient_of_isBehavior Flag.spec τ hbeh hfair hpos hinit)

/-- Safety for one thread `j`, for any property `Φ` implied by its return value. -/
theorem safety_of (j : ThreadId) (hj : j < tp0.length) (Φ : ThreadId → Val → Prop)
    (hΦ : ∀ v, ClientVal j v → Φ j v) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris j Φ τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 j Φ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit hj ?_
  intro _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, Hl, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), clientPost
  isplit
  · ipureintro
    exact fun v => pure_mono (hΦ v)
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  imod init Flag.spec hs $$ [Hl HT] HG with ⟨%μ₁, %μ₂, HP, Hwp⟩
  · iframe
  iapply Hwp $$ HP

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the writer (resp. the reader) has returned, its value is `()` (resp. `1`). -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = vUnit) τ ∧ safetyIris 1 (fun _ v => v = v1) τ :=
  ⟨safety_of 0 (by decide) _ (fun _ h => h) τ hbeh hfair hpos hinit,
    safety_of 1 (by decide) _ (fun _ h => h) τ hbeh hfair hpos hinit⟩

/-- Liveness and safety together, over the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ ∧ (safetyIris 0 (fun _ v => v = vUnit) τ ∧ safetyIris 1 (fun _ v => v = v1) τ) :=
  ⟨adequacy τ hbeh hfair hpos hinit,
    safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.FlagClient
