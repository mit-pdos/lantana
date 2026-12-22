/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagClient

/-! # A thread that waits for a fair coin

`waitZero` flips `chooseNat` until `0`. At any signature, by a thread whose only fair choice is
granted exactly at `0` (its coin, `IsCoin`), it returns with the count of that choice one higher
(`waitZero_spec`): each flip that is not granted gives a credit of the choice's witness, which
pays for the next flip. The
writer of the flag client waits for `0` twice before it sets the flag. The closing signature
`coinSig` has one fair choice, the coin, thread `0`'s `chooseNat`, granted at `0`; under fair
scheduling and the coin's strong fairness, the client satisfies `FlagClient.rClient`
(`adequacy`).

## Main statements
`IsCoin`, `waitZero_spec`, `writer_spec`, `pre`, `adequacy` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Coin
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (v1)
open Lantana.HeapLang.Examples.FlagClient (xLoc reader vUnit returnN clientRes clientPost
  rClient gClient σ0)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The programs -/

/-- `rec wait _ := if chooseNat = 0 then () else wait ()`. -/
def waitZero : Val := hl_val(rec wait _ := if chooseNat() = #0 then #() else wait #())

/-- `λ _, waitZero (); waitZero (); let v := set xLoc; v`. -/
def writer : Val :=
  hl_val(λ _, v(&waitZero) #(); v(&waitZero) #(); let v := v(&Flag.set) #xLoc; v)

/-- The initial pool: the writer (thread `0`) and the reader (thread `1`). -/
abbrev tp0 : ThreadPool Exp := [hl(v(&writer) #()), hl(v(&reader) #())]

/-! ## The coin -/

/-- The fair choice `f` is the coin of the thread `i`: the thread's only fair choice, granted
exactly when its `chooseNat` returns `0`. -/
structure IsCoin {Idx : Type} [FairChoices Idx] (f : Idx) (i : ThreadId) : Prop where
  /-- The choice is the thread's. -/
  thread : (FairChoices.choice f).thread = i
  /-- The thread has no other fair choice. -/
  only : ∀ f', (FairChoices.choice f').thread = i → f' = f
  /-- The choice is granted exactly at `0`. -/
  granted : ∀ n, (FairChoices.choice f).granted n ↔ n = 0

/-! ## The specifications -/

section Specs
variable {S : Sig}

/-- `waitZero` by the thread `i` whose coin is `f`, with the count `e` of `f`: it returns with
the count `e + 1`. Its steps are paid by the bill `D` of the thread, with the fuel `μ` of each
obligation at layer `0`, part of which the witness of `f` at `e` collects to pay for the flips
that are not granted. -/
theorem waitZero_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (f : S.Idx) (e : Nat),
    IsCoin f i →
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Fair.count f e }}
      hl(v(&waitZero) #()) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Fair.count f (e + 1) }} := by
  refine ⟨4 * ▽ + 4, fun i D f e hc => ?_⟩
  obtain ⟨hi, hf, hg⟩ := hc
  lwp_start
  iintro ⟨HD, HF, Hc⟩ HΦ
  icases (Obl.fuel_add_set D 0 (4 * ▽) 4).1 $$ HF with ⟨HFw, HF⟩
  imod Fair.wit_alloc_of_count ⊤ f e $$ Hc with ⟨%k, Hc, #Hw⟩
  icases Fair.fuels_init k f e $$ Hw with ⟨%α, HP⟩
  imod Fair.fuels_add_map k α ∅ D 0 4 $$ HP HFw with HP
  rw [OblMap.empty_union]
  -- By induction on the fuel of the witness: a flip that is not granted pays for the next.
  imod Fair.fuels_ind k α _
    iprop(Fair.count f e -∗ threadExpr i C hl(v(&waitZero) #()) -∗ thCarriers i D -∗
      ([∗set] g ∈ D, Obl.fuel g 0 4) -∗
      (threadExpr i C hl(#()) ∗ thCarriers i D ∗ Fair.count f (e + 1) -∗ Φ hl_val(#())) -∗
      LWP hl(v(&waitZero) #()) @ G ; i ; ⊤ {{ Φ }}) $$ [HP] with HP
  · isplitl []
    · imodintro
      iintro IH
      imodintro
      iintro Hc HT HD HF HΦ
      ihave HF := Obl.fuels_init D 4 0 $$ HF
      lwp_rec
      icases Obl.fuels_add_nat _ (m₁ := 1) (m₂ := 2) rfl $$ HF with ⟨HF1, HF⟩
      ihave Hpre := stepPre_nil i D $$ HD HF1
      lwp_apply glwp_chooseNat_fair (k := k) hi hf $$ [$Hpre $Hc $Hw] with
        %n ⟨HT, ⟨HD, -⟩, (⟨%hn, Hc⟩ | ⟨%hn, Hc, Hcr⟩)⟩
      · obtain rfl : n = 0 := (hg n).1 hn
        lwp_pures
        lwp_value
        imodintro
        iapply HΦ
        iframe HT HD Hc
      · imod IH $$ Hcr with ⟨Fs, HP⟩
        ihave Fs := (BigSepM.bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 lm.2) D
          ((0 : Layer), (4 : Measure))).1 $$ Fs
        have hn0 : n ≠ 0 := mt (hg n).2 hn
        lwp_pures
        rw [show (hl_val(#(n : Int)) == hl_val(#0)) = false by simp [hn0]]
        lwp_pures
        iapply HP $$ Hc HT HD Fs HΦ
    · iexact HP
  iapply HP $$ Hc HT HD HF HΦ

section Writer
variable {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  (F : FlagSpec S flagTr tokenTr)

/-- The writer, by the thread `i` whose coin is `f`, waits for `0` twice, then sets the flag,
discharging its obligation `k`, and returns `()`; its steps are paid by the bill `{k, kl}` of the
thread, whose children they are, with the fuel `μ` of each at layer `0`; `kl` stays a child of
the thread. -/
theorem writer_spec : ∃ μ : Measure, ∀ (i : ThreadId) (k kl : OblId) (f : S.Idx) (e : Nat),
    IsCoin f i →
    l{{ thCarriers i {k, kl} ∗ ([∗set] g ∈ ({k, kl} : OblIds), Obl.fuel g 0 μ) ∗
        thKids i {k, kl} ∗ ⌜k ≠ kl⌝ ∗ oblKids k ∅ ∗ F.flagTk xLoc k ∗ F.isFlag xLoc k 0 ∗
        Fair.count f e }}
      hl(v(&writer) #()) @ i
    l{{ RET vUnit; thCarriers i {kl} ∗ thKids i {kl} }} := by
  obtain ⟨μw, hw⟩ := waitZero_spec (S := S)
  obtain ⟨μs, hset⟩ := F.set_spec
  refine ⟨7 + μw + μw + μs, fun i k kl f e hf => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hne, Hkk, HU, #Hflag, Hc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hw₂⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hw₁⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold writer
  lwp_pures
  lwp_apply hw i {k, kl} f e hf $$ [$HD $Hw₁ $Hc] with ⟨HT, HD, Hc⟩
  lwp_pures
  lwp_apply hw i {k, kl} f (e + 1) hf $$ [$HD $Hw₂ $Hc] with ⟨HT, HD, -⟩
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

end Writer

end Specs

/-! ## The premise of the adequacy theorem -/

section Premise
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- The premise of the adequacy theorem at the initial configuration, over any flag, at a
signature where `f` is the coin of the writer (thread `0`): from the initial resources, the flag
and the commitments are allocated, their resource `clientRes` guarantees `gClient`, and from it
each thread runs its program and terminates with its value, the writer with the count of `f`. -/
theorem pre (F : FlagSpec S flagTr tokenTr) (f : S.Idx) (hf : IsCoin f 0) :
    S.initRes σ0 tp0 ⊢ |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp),
      (P ⊨ₜ[s] gClient flagTr tokenTr) ∗ P ∗
        (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp0, LWP e @ j {{ lwp.liftTerm j clientPost }}) := by
  obtain ⟨μ₁, hw⟩ := writer_spec F
  obtain ⟨μ₂, hr⟩ := FlagClient.reader_spec F
  iintro ⟨⟨⟨HT0, HA0, HK0, HD0⟩, ⟨HT1, HA1, HK1, HD1⟩, -⟩, Hc, Hh⟩
  classical
  icases (Fair.counts_delete (f := f) rfl).1 $$ Hc with ⟨Hc, -⟩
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
  · iapply FlagClient.guar_clientRes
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
  isplitl [HT0 HA0 HK0 HD0 Hk Hkl₁ Htk U₁ Fs Hc]
  · iapply Sig.glwp_mupd
    iapply hw 0 k kl₁ f 0 hf [] $$ [$HT0 $HD0 $Fs $HK0 $Hk $Htk $Hflag $Hc]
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
    iapply hr 1 k kl₂ [] $$ [$HT1 $HD1 $Fkl₂ $Hflag]
    iintro ⟨HT, -⟩
    imod Sig.terminate_finally 1 ⊤ v1 kl₂ 0 returnN $$ HT HA1 HK1 Hkl₂ U₂ with ⟨-, Hdone⟩
    imodintro
    isplitl
    · iexact Hdone
    ipureintro
    rfl
  iempintro

end Premise

/-! ## The closing signature -/

/-- The coin: thread `0`'s `chooseNat`, granted when it returns `0`. -/
local instance coinChoices : FairChoices Unit := ⟨fun _ => ⟨0, (· = 0)⟩⟩

/-- The signature whose one fair choice is the coin. -/
abbrev coinSig : Sig := heapSig (Idx := Unit)

/-- The coin's action: enabled where thread `0` is at a `chooseNat`, granted when that step
returns `0`. -/
def coin : Fairness.Action (Cfg Exp State) := (FairChoices.choice ()).action

/-- The one fair choice of the closing signature is the coin of thread `0`. -/
theorem isCoin_unit : IsCoin () 0 := ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩

/-! ## Adequacy -/

/-- In every behavior from the initial configuration on which the threads are fairly scheduled
and the coin is strongly fair, the flag is always `0` until `1`, or `1`, the writer returns `()`
and the reader returns `1`. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hcoin : coin.strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rClient τ :=
  FlagClient.gClient_external_subset τ (Sig.plwp_adequacy_temporal (S := coinSig)
    (pre Flag.spec () isCoin_unit)
    ⟨hbeh, hfair, FairChoices.hold_iff_strongFair.2 fun _ => hcoin, hpos, hinit⟩)

end Lantana.HeapLang.Examples.Coin

end
