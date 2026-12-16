/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagClient
public import Lantana.Budget.HeapLang.Examples.FlagSpec

/-! # A client of the flag, with units

The writer and the reader of `Lantana.HeapLang.Examples.FlagClient` against the specifications
of `Flag.Budgeted`.  The writer has funds at the layer `0` and the reader at `2`; the flag's
obligation is at `flagLayer` (`1`), which the reader waits for.  The obligations are created with
their seeds (`Budget.seed`), so `clientRes` and `pre` name no measure.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagClient.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (v0 v1)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of the writer, which calls `Flag.set`. -/
abbrev writerDepth : Depth := Depth.above [Flag.Budgeted.setDepth]

/-- The depth of the reader, which calls `Flag.wait`. -/
abbrev readerDepth : Depth := Depth.above [Flag.Budgeted.waitDepth]

section Specs
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  {F : FlagSpec GF flagTr tokenTr}

/-- The writer sets the flag, discharging its obligation `k`, and returns. -/
theorem writer_spec (B : F.Budgeted) (L : Layer) (i : ThreadId) (k kl : OblId) (ℓ : Layer) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&writer) #()) ∗ thActive i ∗ thKids i {k, kl} ∗
          thCarriers i {k, kl} ∗ Budget.unit {k, kl} L writerDepth ∗ ⌜k ≠ kl⌝ ∗
          oblKids k ∅ ∗ oblKids kl ∅ ∗ F.flagTk xLoc k ∗
            finallyI returnN kl 1 (exits vUnit @ i) ∗
          F.isFlag xLoc k ℓ }}}
        hl(v(&writer) #()) @ i
      l{{{ RET vUnit; threadExpr i [] hl(#()) ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) vUnit }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hk, Hkl, Htk, HFl, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold writer xVal
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #xLoc) HT
  gas_unit HB : Flag.Budgeted.setDepth
  iapply B.set_thread_spec L i xLoc {k, kl} k ℓ _ $$ [HT HK HG HB Hk Htk]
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
  ihave HGas := Budget.gas_subset _ _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HGas
  gas_step
  gas_step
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

/-- The reader waits for the flag and returns `1`, at the layers whose funds are above the
flag's witness layer. -/
theorem reader_spec (B : F.Budgeted) (L : Layer) (i : ThreadId) (k kl : OblId) (ℓ : Layer)
    (h : ℓ < L) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&reader) #()) ∗ thActive i ∗ thKids i {kl} ∗
          thCarriers i {kl} ∗ Budget.unit {kl} L readerDepth ∗ oblKids kl ∅ ∗
            finallyI returnN kl 1 (exits v1 @ i) ∗
          F.isFlag xLoc k ℓ }}}
        hl(v(&reader) #()) @ i
      l{{{ RET v1; threadExpr i [] hl(#1) ∗ lwp.liftTerm i (fun _ _ => iprop(True)) v1 }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, Hkl, HFl, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold reader xVal
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #xLoc) HT
  gas_unit HB : Flag.Budgeted.waitDepth
  iapply B.wait_spec L i xLoc {kl} k ℓ h _ $$ [HT HG HB]
  · iframe HT HG HB
    iexact Hflag
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  gas_step
  gas_step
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

/-- The layer of the flag's obligation: the writer, with funds of the layer `0`, carries it, and
the reader, with funds of the layer `2`, waits for it. -/
abbrev flagLayer : Layer := 1

/-- The commitments of the writer (thread `0`) and the reader (thread `1`), and their resources. -/
def clientRes (F : FlagSpec GF flagTr tokenTr) : IProp GF :=
  iprop(∃ k kl₁ kl₂ : OblId, ⌜k ≠ kl₁⌝ ∗ F.isFlag xLoc k flagLayer ∗ F.flagTk xLoc k ∗
    finallyI returnN kl₁ 1 (exits vUnit @ 0) ∗ finallyI returnN kl₂ 1 (exits v1 @ 1) ∗
    (thKids 0 {k, kl₁} ∗ thCarriers 0 {k, kl₁} ∗ oblKids k ∅ ∗ oblKids kl₁ ∅ ∗
      thKids 1 {kl₂} ∗ thCarriers 1 {kl₂} ∗ oblKids kl₂ ∅ ∗
      Budget.seed {k, kl₁} flagLayer ∗ Budget.seed {kl₂} 3))

instance clientRes_hasRank : HasRank (clientRes F) (Rank.succ F.rank) := by
  unfold clientRes; exact HasRank.mono RankLe.le

/-- From the threads' tokens, the flag's location and the threads' running handles, empty sets
of children and empty bills: the flag, the commitments, and the `lWP`s from them. -/
theorem pre (B : F.Budgeted) :
    (threadExpr 0 [] hl(v(&writer) #()) : IProp GF) ⊢ threadExpr 1 [] hl(v(&reader) #()) -∗
      xLoc ↦ some v0 -∗ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗ thActive 1 -∗
      thKids 1 ∅ -∗ thCarriers 1 ∅ -∗
      |={⊤}=>m clientRes F ∗
        (clientRes F -∗ |={⊤}=>m
          lWP hl(v(&writer) #()) @ 0; ⊤ {{ lwp.liftTerm 0 clientPost }} ∗
          lWP hl(v(&reader) #()) @ 1; ⊤ {{ lwp.liftTerm 1 clientPost }}) := by
  iintro HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1
  imod F.isFlag_init ⊤ xLoc (.thread 0) ∅ ∅ flagLayer 1 $$ [] Hl HG0 HB0 with
    ⟨%k, -, HG0, HB0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod untilI_alloc (E := ⊤) (.thread 0) _ _ flagLayer 1 $$ [] HG0 HB0 with
    ⟨%kl₁, %hkl₁, HG0, HB0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %returnN %iprop(True) %(exits vUnit @ 0) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance [] with U₁
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread 1) ∅ ∅ 3 1 $$ [] HG1 HB1 with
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
  isplitl [Htk U₁ U₂ HG0 HB0 Hk Hkl₁ HG1 HB1 Hkl₂ Fk Fkl₁ Fkl₂]
  · unfold clientRes finallyI
    iexists k, kl₁, kl₂
    isplitr
    · ipureintro
      exact hne
    isplitr
    · iexact Hflag
    iframe Htk U₁ U₂ Hk Hkl₁ Hkl₂
    isplitl [HG0]
    · iapply Par.kids_congr h0 $$ HG0
    isplitl [HB0]
    · iapply Th.carriers_congr h0 $$ HB0
    isplitl [HG1]
    · iapply Par.kids_congr h1 $$ HG1
    isplitl [HB1]
    · iapply Th.carriers_congr h1 $$ HB1
    isplitr [Fkl₂]
    · iapply (Budget.seed_pair hne _).mpr
      iframe
    · iapply (Budget.seed_singleton kl₂ 3).mpr $$ Fkl₂
  iintro HP
  unfold clientRes
  icases HP with
    ⟨%k, %kl₁, %kl₂, %hne, #Hflag, Htk, HF₁, HF₂, HG0, HB0, Hk, Hkl₁, HG1, HB1, Hkl₂, Fs, Fkl₂⟩
  imod Budget.seed_unit (L := 0) (by layer_lt) writerDepth $$ Fs with Fs
  imod Budget.seed_unit (L := 2) (by layer_lt) readerDepth $$ Fkl₂ with Fkl₂
  imodintro
  isplitl [HT0 HA0 HG0 HB0 Hk Hkl₁ Htk HF₁ Fs]
  · iapply writer_spec B 0 0 k kl₁ flagLayer $$ [HT0 HA0 HG0 HB0 Fs Hk Hkl₁ Htk HF₁]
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
  · iapply reader_spec B 2 1 k kl₂ flagLayer (by layer_lt) $$ [HT1 HA1 HG1 HB1 Fkl₂ Hkl₂ HF₂]
    · iframe
      iexact Hflag
    iintro ⟨-, Hd⟩
    unfold lwp.liftTerm
    icases Hd with ⟨Hd, -⟩
    iframe Hd
    ipureintro
    rfl

end Specs

/-! ## The guarantee -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

theorem guar_clientRes (F : FlagSpec GF flagTr tokenTr) :
    ⊢@{IProp GF} clientRes F ⊨ₜ gClient flagTr tokenTr := by
  unfold clientRes gClient
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- The initial resources of the threads, and their `lWP`s (the common part of the adequacy
proofs). -/
theorem init {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    {F : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      FlagSpec ExGF flagTr tokenTr}
    (B : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      FlagSpec.Budgeted F)
    {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [TemporalGS Exp State Empty ExGF]
    [FairChoices Idx] (hs : HeapStateGS ExGF) :
    letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
    bigSepM (M := HeapF) (fun l v => l ↦ v) σ0.heap ∗
      ([∗list] j ↦ e ∈ tp0, threadExpr j [] e) ⊢
      ([∗list] j ∈ List.range tp0.length, thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) -∗
      |={⊤}=>m clientRes F ∗
        (clientRes F -∗
          |={⊤}=>m [∗list] j ↦ e ∈ tp0, lWP e @ j; ⊤ {{ lwp.liftTerm j clientPost }}) := by
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  iintro ⟨Hl, HT⟩ HG
  rw [show List.range (List.length tp0) = [0, 1] from rfl]
  icases BigSepL.bigSepL_cons.mp $$ HG with ⟨⟨HA0, HG0, HB0⟩, HG⟩
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA1, HG1, HB1⟩
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨HT0, HT⟩
  ihave HT1 := BigSepL.bigSepL_singleton.mp $$ HT
  icases (BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)).mp $$ Hl with ⟨Hl, -⟩
  imod pre B $$ HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1 with ⟨HP, Hwp⟩
  imodintro
  iframe HP
  iintro HP
  imod Hwp $$ HP with ⟨W0, W1⟩
  imodintro
  iapply BigSepL.bigSepL_cons.mpr
  iframe W0
  iapply BigSepL.bigSepL_singleton.mpr
  iexact W1

/-- Over any flag that meets the specifications of `Flag.Budgeted`, in every fair behavior from
the initial configuration, the guarantee of the client's resources holds. -/
theorem gClient_of_isBehavior {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    {F : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      FlagSpec ExGF flagTr tokenTr}
    (B : ∀ {Idx : Type} [InvGS ExGF] [ModelGS Idx ExGF] [HeapGS ExGF] [FairChoices Idx],
      FlagSpec.Budgeted F)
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
  imod init B hs $$ [Hl HT] HG with ⟨HP, Hwp⟩
  · iframe
  imodintro
  iexists _, ⟨clientRes F, HasRank.fits⟩
  isplitr
  · iapply guar_clientRes
  iframe

/-- In every fair behavior from the initial configuration, the flag is `0` until it is `1`, and
then `1`, the writer returns `()` and the reader returns `1`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ :=
  gClient_external_subset τ (gClient_of_isBehavior Flag.Budgeted.spec τ hbeh hfair hpos hinit)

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
  imod init Flag.Budgeted.spec hs $$ [Hl HT] HG with ⟨HP, Hwp⟩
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

end Lantana.HeapLang.Examples.FlagClient.Budgeted
