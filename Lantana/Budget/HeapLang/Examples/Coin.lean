/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Coin
public import Lantana.Budget.HeapLang.Examples.FlagClient

/-! # A thread that waits for a fair coin, with units

`waitZero` and the writer of `Lantana.HeapLang.Examples.Coin` with `Budget.unit` in place of a
measure.  The wait for the coin is `Budget.gas_fair_ind`: each pass has the gas of the body.  The
client's resources are those of `FlagClient.Budgeted`, which name no measure.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Coin.Budgeted

open Iris Iris.BI Iris.Std Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag v0 v1)
open Lantana.HeapLang.Examples.FlagClient (xLoc xVal reader vUnit writerReturnN clientPost
  rClient gClient σ0)
open Lantana.HeapLang.Examples.FlagClient.Budgeted (clientRes flagLayer)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

attribute [local instance] coinChoices

/-- The depth of `waitZero`, which calls nothing. -/
abbrev waitZeroDepth : Depth := Depth.above []

/-- The depth of the writer, which calls `waitZero` and `Flag.set`. -/
abbrev writerDepth : Depth := Depth.above [waitZeroDepth, Flag.Budgeted.setDepth]

section Specs
variable {GF : BundledGFunctors} [ModelGS Unit GF] [HeapGS GF]

/-- `waitZero` by thread `0`, with the count `e` of the coin: it returns with the count
`e + 1`, at every wait level. -/
theorem waitZero_spec (w : WaitLevel) (lc : Fuel) (G : OblIds) (C : List ECtxItem) (e : Nat) :
    ⊢@{IProp GF} l{{{ threadExpr 0 C hl(v(&waitZero) #()) ∗ thCarriers 0 G ∗
          Budget.unit G w waitZeroDepth ∗ Fair.count () e }}}
        hl(v(&waitZero) #()) @ 0
      l{{{ RET hl_val(#()); threadExpr 0 C hl(#()) ∗ £ₒ lc ∗ thCarriers 0 G ∗
        Fair.count () (e + 1) }}} := by
  iintro %Φ !> ⟨HT, HG, HB, Hc⟩ HΦ
  imod Budget.enter_wait $$ HB with HW
  imod Fair.wit_alloc_of_count ⊤ () e $$ Hc with ⟨%k, Hc, #Hw⟩
  icases Fair.fuels_init k () e $$ Hw with ⟨%α, HP⟩
  imod Budget.gas_fair_ind k α
    iprop(Fair.count () e -∗ threadExpr 0 C hl(v(&waitZero) #()) -∗ thCarriers 0 G -∗
      (threadExpr 0 C hl(#()) ∗ £ₒ lc ∗ thCarriers 0 G ∗ Fair.count () (e + 1) -∗
        Φ hl_val(#())) -∗
      lWP hl(v(&waitZero) #()) @ 0 {{ Φ }}) $$ HW HP [] with HP
  · imodintro
    iintro IH
    imodintro
    iintro HGas Hc HT HG HΦ
    unfold waitZero
    gas_step
    lwp_expr_simp
    lwp_bind hl(chooseNat()) HT
    gas_fuel HF1
    iapply lwp_chooseNat_fair (o := 0) (f := ()) (k := k) rfl (fun _ _ => rfl)
      $$ [HT HG HF1 Hc]
    · iframe HT Hc Hw
      iapply stepPre_nil $$ HG HF1
    iintro %n ⟨HT, ⟨-, HG, -⟩, Hn⟩
    ihave HT := (threadExpr_fill 0 C _ _).mpr $$ HT
    lwp_expr_simp
    icases Hn with (⟨%hn, Hc⟩ | ⟨%hn, Hc, Hcr⟩)
    · obtain rfl : n = 0 := hn
      gas_step
      rw [show (hl_val(#((0 : Nat) : Int)) == hl_val(#0)) = true from rfl]
      gas_step with Hlc : lc
      iapply lwp_value'
      iapply HΦ
      iframe
    · gas_step
      rw [show (hl_val(#(n : Int)) == hl_val(#0)) = false by simp [show n ≠ 0 from hn]]
      gas_step
      imod IH $$ Hcr with HP
      iapply HP $$ Hc HT HG HΦ
  iapply HP $$ Hc HT HG HΦ

/-- The writer waits for `0` twice, then sets the flag, discharging its obligation `k`, and
returns. -/
theorem writer_spec (w : WaitLevel) (k kl : OblId) (ℓ : Layer) (e : Nat) :
    ⊢@{IProp GF} l{{{ threadExpr 0 [] hl(v(&writer) #()) ∗ thActive 0 ∗ thKids 0 {k, kl} ∗
          thCarriers 0 {k, kl} ∗ Budget.unit {k, kl} w writerDepth ∗ ⌜k ≠ kl⌝ ∗
          oblKids k ∅ ∗ oblKids kl ∅ ∗ flagTk xLoc k ∗
            finallyI writerReturnN kl 1 (exits vUnit @ 0) ∗
          isFlag xLoc k ℓ ∗ Fair.count () e }}}
        hl(v(&writer) #()) @ 0
      l{{{ RET vUnit; threadExpr 0 [] hl(#()) ∗
        lwp.liftTerm 0 (fun _ _ => iprop(True)) vUnit }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hk, Hkl, Htk, HFl, #Hflag, Hc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold writer xVal
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&waitZero) #()) HT
  gas_unit HB : waitZeroDepth
  iapply waitZero_spec w 0 {k, kl} _ e $$ [HT HG HB Hc]
  · iframe
  iintro ⟨HT, -, HG, Hc⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&waitZero) #()) HT
  gas_unit HB : waitZeroDepth
  iapply waitZero_spec w 0 {k, kl} _ (e + 1) $$ [HT HG HB Hc]
  · iframe
  iintro ⟨HT, -, HG, -⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #xLoc) HT
  gas_unit HB : Flag.Budgeted.setDepth
  iapply Flag.Budgeted.set_thread_spec w 1 0 xLoc {k, kl} k ℓ _ $$ [HT HK HG HB Hk Htk]
  · iframe
    isplitl
    · ipureintro
      simp
    · iexact Hflag
  iintro ⟨HT, Hlc, HK, HG, -⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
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
  ihave Hlc := tlc_one_nat.mpr $$ Hlc
  imod threadExpr_terminate_finally 0 ⊤ vUnit kl writerReturnN (fun _ _ => CoPset.mem_full)
    $$ HT Hlc HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial

/-- From the threads' tokens, the flag's location, the threads' running handles, empty sets of
children and empty bills, and the count of the coin: the flag, the commitments, and the `lWP`s
from them. -/
theorem pre :
    threadExpr (GF := GF) 0 [] hl(v(&writer) #()) ⊢ threadExpr 1 [] hl(v(&reader) #()) -∗
      xLoc ↦ some v0 -∗ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗ thActive 1 -∗
      thKids 1 ∅ -∗ thCarriers 1 ∅ -∗ Fair.count () 0 -∗
      |={⊤}=>m clientRes ∗
        (clientRes -∗ |={⊤}=>m
          lWP hl(v(&writer) #()) @ 0; ⊤ {{ lwp.liftTerm 0 clientPost }} ∗
          lWP hl(v(&reader) #()) @ 1; ⊤ {{ lwp.liftTerm 1 clientPost }}) := by
  iintro HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1 Hc
  imod Flag.isFlag_init ⊤ xLoc (.thread 0) ∅ ∅ flagLayer 1 $$ [] Hl HG0 HB0 with
    ⟨%k, -, HG0, HB0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod untilI_alloc (E := ⊤) (.thread 0) _ _ (WaitLevel.oblLayer 0) 1 $$ [] HG0 HB0 with
    ⟨%kl₁, %hkl₁, HG0, HB0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %writerReturnN %iprop(True) %(exits vUnit @ 0) [] with U₁
  · inext
    ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread 1) ∅ ∅ (WaitLevel.oblLayer 1) 1 $$ [] HG1 HB1 with
    ⟨%kl₂, -, HG1, HB1, Hkl₂, Fkl₂, -, A₂⟩
  · iapply Par.le_thread
  imod A₂ $$ %⊤ %writerReturnN %iprop(True) %(exits v1 @ 1) [] with U₂
  · inext
    ipureintro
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
    · unfold Budget.seed
      iapply (bigSepS_pair hne).mpr
      iframe
    · iapply (Budget.seed_singleton kl₂ 1).mpr $$ Fkl₂
  iintro HP
  unfold clientRes
  icases HP with
    ⟨%k, %kl₁, %kl₂, %hne, #Hflag, Htk, HF₁, HF₂, HG0, HB0, Hk, Hkl₁, HG1, HB1, Hkl₂, Fs, Fkl₂⟩
  imod Budget.seed_unit (w := 0) Ordinals.Ordinal.le_rfl writerDepth $$ Fs with Fs
  imod Budget.seed_unit (w := 1) Ordinals.Ordinal.le_rfl FlagClient.Budgeted.readerDepth
    $$ Fkl₂ with Fkl₂
  imodintro
  isplitl [HT0 HA0 HG0 HB0 Hk Hkl₁ Htk HF₁ Fs Hc]
  · iapply writer_spec 0 k kl₁ flagLayer 0 $$ [HT0 HA0 HG0 HB0 Fs Hk Hkl₁ Htk HF₁ Hc]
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
  · iapply FlagClient.Budgeted.reader_spec 1 1 k kl₂ flagLayer
      (WaitLevel.oblLayer_lt_fundLayer Ordinals.Ordinal.zero_lt_one) $$
      [HT1 HA1 HG1 HB1 Fkl₂ Hkl₂ HF₂]
    · iframe
      iexact Hflag
    iintro ⟨-, Hd⟩
    unfold lwp.liftTerm
    icases Hd with ⟨Hd, -⟩
    iframe Hd
    ipureintro
    rfl

end Specs

/-! ## Adequacy -/

/-- In every behavior from the initial configuration on which the threads are fairly scheduled
and the coin is strongly fair, the flag is `0` until it is `1`, and then `1`, the writer returns
`()` and the reader returns `1`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hcoin : coin.strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ := by
  refine lwp_adequacy_temporal (GF := ExFairGF Unit) σ0 tp0 gClient rClient
    FlagClient.gClient_external_subset τ hbeh hfair
    (FairChoices.hold_iff_strongFair.2 fun _ => hcoin) hpos hinit ?_
  intro _ _
  refine ⟨4, ?_⟩
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, Hl, -, HT⟩
  letI : HeapGS (ExFairGF Unit) := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), clientPost
  isplitl [Hσ]
  · iexact Hσ
  iintro - HG Hc
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0, 1] from rfl]
  icases BigSepL.bigSepL_cons.mp $$ HG with ⟨⟨HA0, HG0, HB0⟩, HG⟩
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA1, HG1, HB1⟩
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨HT0, HT⟩
  ihave HT1 := BigSepL.bigSepL_singleton.mp $$ HT
  icases (BigSepM.bigSepM_insert (LawfulPartialMap.get?_empty _)).mp $$ Hl with ⟨Hl, -⟩
  ihave Hc := (Fair.counts_const () 0).1 $$ Hc
  imod pre $$ HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1 Hc with ⟨HP, Hwp⟩
  imodintro
  iexists clientRes
  isplitr
  · iapply FlagClient.Budgeted.guar_clientRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with ⟨W0, W1⟩
  imodintro
  iapply BigSepL.bigSepL_cons.mpr
  iframe W0
  iapply BigSepL.bigSepL_singleton.mpr
  iexact W1

end Lantana.HeapLang.Examples.Coin.Budgeted
