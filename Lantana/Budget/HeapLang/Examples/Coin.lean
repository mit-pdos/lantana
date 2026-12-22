/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Coin
public import Lantana.Budget.HeapLang.Examples.FlagClient

/-! # A thread that waits for a fair coin, paid by units

The example `Lantana.HeapLang.Examples.Coin` with a unit of a depth in place of fuel of a measure.
`waitZero` has the depth `waitZeroDepth` and is paid by a unit of it for each obligation of the
bill of the thread, in fuel of any layer `L`: its wait is on the witness of the coin, not on an
obligation, so no layer bounds it. The unit pays a wait on that witness (`Budget.enter_wait`),
each pass of which has the gas of the body, and a flip that is not granted gives a credit of the
witness, which pays the next pass (`Budget.gas_fair_ind`). The writer has the depth `writerDepth`,
above those of `waitZero` and `Flag.set`, and is stated over any flag that meets the
specifications paid by units, as the reader and the resource of the client paid by units
(`FlagClient.Budgeted`), which the premise reuses. The programs, the coin, the closing signature
and the statement of the closed theorem are the example's.

## Main statements
`waitZeroDepth`, `writerDepth`, `waitZero_spec`, `writer_spec`, `pre`, `adequacy` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Coin.Budgeted
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (v1)
open Lantana.HeapLang.Flag.Budgeted (setDepth)
open Lantana.HeapLang.Examples.FlagClient (xLoc reader vUnit returnN clientPost rClient gClient
  σ0)
open Lantana.HeapLang.Examples.FlagClient.Budgeted (clientRes flagLayer readerDepth)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The depth of `waitZero`, which calls nothing. -/
abbrev waitZeroDepth : Depth := Depth.above []

/-- The depth of the writer, which calls `waitZero` and `Flag.set`. -/
abbrev writerDepth : Depth := Depth.above [waitZeroDepth, setDepth]

/-! ## The specifications -/

section Specs
variable {S : Sig}

/-- `waitZero` by the thread `i` whose coin is `f`, with the count `e` of `f`: it returns with
the count `e + 1`. It is paid by a unit of `waitZeroDepth` for each obligation of the bill `D` of
the thread, in fuel of any layer `L`; each flip that is not granted gives a credit of the witness
of `f` at `e`, which pays for the next. -/
theorem waitZero_spec (L : Layer) (i : ThreadId) (D : OblIds) (f : S.Idx) (e : Nat)
    (hc : IsCoin f i) :
    l{{ thCarriers i D ∗ Budget.unit D L waitZeroDepth ∗ Fair.count f e }}
      hl(v(&waitZero) #()) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Fair.count f (e + 1) }} := by
  obtain ⟨hi, hf, hg⟩ := hc
  lwp_start
  iintro ⟨HD, HB, Hc⟩ HΦ
  imod Budget.enter_wait $$ HB with HW
  imod Fair.wit_alloc_of_count ⊤ f e $$ Hc with ⟨%k, Hc, #Hw⟩
  icases Fair.fuels_init k f e $$ Hw with ⟨%α, HP⟩
  -- By induction on the fuel of the witness: a flip that is not granted pays for the next.
  imod Budget.gas_fair_ind k α
    iprop(Fair.count f e -∗ threadExpr i C hl(v(&waitZero) #()) -∗ thCarriers i D -∗
      (threadExpr i C hl(#()) ∗ thCarriers i D ∗ Fair.count f (e + 1) -∗ Φ hl_val(#())) -∗
      LWP hl(v(&waitZero) #()) @ G ; i ; ⊤ {{ Φ }}) $$ HW HP [] with HP
  · iintro !> IH
    imodintro
    iintro HGas Hc HT HD HΦ
    unfold waitZero
    gas_pures
    gas_fuel HF1
    ihave Hpre := stepPre_nil i D $$ HD HF1
    lwp_apply glwp_chooseNat_fair (k := k) hi hf $$ [$Hpre $Hc $Hw] with
      %n ⟨HT, ⟨HD, -⟩, (⟨%hn, Hc⟩ | ⟨%hn, Hc, Hcr⟩)⟩
    · obtain rfl : n = 0 := (hg n).1 hn
      gas_pures
      lwp_value
      imodintro
      iapply HΦ
      iframe HT HD Hc
    · imod IH $$ Hcr with HP
      have hn0 : n ≠ 0 := mt (hg n).2 hn
      gas_step
      rw [show (hl_val(#(n : Int)) == hl_val(#0)) = false by simp [hn0]]
      gas_step
      iapply HP $$ Hc HT HD HΦ
  iapply HP $$ Hc HT HD HΦ

section Writer
variable {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  {F : FlagSpec S flagTr tokenTr} (FB : FlagSpec.Budgeted F)

include FB in
/-- The writer, by the thread `i` whose coin is `f`, waits for `0` twice, then sets the flag,
discharging its obligation `k`, and returns `()`; it is paid by a unit of `writerDepth` for each
obligation of the bill `{k, kl}` of the thread, whose children they are, in fuel of any layer `L`;
`kl` stays a child of the thread. -/
theorem writer_spec (L : Layer) (i : ThreadId) (k kl : OblId) (ℓ : Layer) (f : S.Idx) (e : Nat)
    (hf : IsCoin f i) :
    l{{ thCarriers i {k, kl} ∗ Budget.unit {k, kl} L writerDepth ∗ thKids i {k, kl} ∗ ⌜k ≠ kl⌝ ∗
        oblKids k ∅ ∗ F.flagTk xLoc k ∗ F.isFlag xLoc k ℓ ∗ Fair.count f e }}
      hl(v(&writer) #()) @ i
    l{{ RET vUnit; thCarriers i {kl} ∗ thKids i {kl} }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hne, Hkk, HU, #Hflag, Hc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold writer
  gas_pures
  gas_unit HB : waitZeroDepth
  lwp_apply waitZero_spec L i {k, kl} f e hf $$ [$HD $HB $Hc] with ⟨HT, HD, Hc⟩
  gas_pures
  gas_unit HB : waitZeroDepth
  lwp_apply waitZero_spec L i {k, kl} f (e + 1) hf $$ [$HD $HB $Hc] with ⟨HT, HD, -⟩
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

end Writer

end Specs

/-! ## The premise of the adequacy theorem -/

section Premise
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  {F : FlagSpec S flagTr tokenTr}

/-- The premise of the adequacy theorem at the initial configuration, over any flag that meets
the specifications paid by units, at a signature where `f` is the coin of the writer (thread `0`):
from the initial resources, the flag and the commitments are allocated, each obligation with a
seed; their resource `clientRes` guarantees `gClient`, and from it each thread pays its unit from
the seeds of its obligations, runs its program and terminates with its value, the writer with the
count of `f`. -/
theorem pre (FB : FlagSpec.Budgeted F) (f : S.Idx) (hf : IsCoin f 0) :
    S.initRes σ0 tp0 ⊢ |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp),
      (P ⊨ₜ[s] gClient flagTr tokenTr) ∗ P ∗
        (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp0, LWP e @ j {{ lwp.liftTerm j clientPost }}) := by
  iintro ⟨⟨⟨HT0, HA0, HK0, HD0⟩, ⟨HT1, HA1, HK1, HD1⟩, -⟩, Hc, Hh⟩
  classical
  icases (Fair.counts_delete (f := f) rfl).1 $$ Hc with ⟨Hc, -⟩
  icases (BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)).1 $$ Hh with ⟨Hl, -⟩
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ flagLayer 1 $$ [] HK0 HD0 with
    ⟨%kl₁, -, HK0, HD0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %0 %returnN %code(exits vUnit @ 0) with U₁
  imod F.isFlag_init (E := ⊤) xLoc (.thread 0) _ _ flagLayer 1 $$ [] Hl HK0 HD0 with
    ⟨%k, %hk, HK0, HD0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod Level.finallyI_alloc (E := ⊤) (.thread 1) ∅ ∅ FlagClient.Budgeted.readerLayer 1 $$ []
    HK1 HD1 with ⟨%kl₂, -, HK1, HD1, Hkl₂, Fkl₂, -, A₂⟩
  · iapply Par.le_thread
  imod A₂ $$ %⊤ %0 %returnN %code(exits v1 @ 1) with U₂
  have hne : k ≠ kl₁ := fun h => hk (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists Rank.succ F.level, clientRes F
  isplitr
  · iapply FlagClient.Budgeted.guar_clientRes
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
  isplitl [HT0 HA0 HK0 HD0 Hk Hkl₁ Htk U₁ HB₁ Hc]
  · iapply Sig.glwp_mupd
    iapply writer_spec FB 0 0 k kl₁ flagLayer f 0 hf [] $$
      [$HT0 $HD0 $HB₁ $HK0 $Hk $Htk $Hflag $Hc]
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
    iapply FlagClient.Budgeted.reader_spec FB 2 1 k kl₂ flagLayer (by layer_lt) [] $$
      [$HT1 $HD1 $HB₂ $Hflag]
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

attribute [local instance] coinChoices

/-- In every behavior from the initial configuration on which the threads are fairly scheduled
and the coin is strongly fair, the flag is always `0` until `1`, or `1`, the writer returns `()`
and the reader returns `1`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hcoin : coin.strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ :=
  FlagClient.gClient_external_subset τ (Sig.plwp_adequacy_temporal (S := coinSig)
    (pre Flag.Budgeted.spec () isCoin_unit)
    ⟨hbeh, hfair, FairChoices.hold_iff_strongFair.2 fun _ => hcoin, hpos, hinit⟩)

end Lantana.HeapLang.Examples.Coin.Budgeted

end
