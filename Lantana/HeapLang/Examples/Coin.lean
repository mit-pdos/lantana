/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagClient

/-! # A thread that waits for a fair coin

The program's one fair choice (`coinChoices`) is thread `0`'s `chooseNat`, granted when it
returns `0`; `coin` is its action.  `waitZero` flips until `0` (`waitZero_spec`), and the client
of the flag whose writer waits for `0` twice before it sets the flag satisfies
`FlagClient.rClient` under fair scheduling and the coin's strong fairness (`adequacy`).
See `docs/fairness.md`, §6. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Coin

open Iris Iris.BI Iris.Std Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag v0 v1)
open Lantana.HeapLang.Examples.FlagClient (xLoc xVal reader vUnit returnN clientRes clientPost
  rClient gClient σ0)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The coin -/

/-- The program's fair choice: thread `0`'s `chooseNat`, granted when it returns `0`. -/
local instance coinChoices : FairChoices Unit := ⟨fun _ => ⟨0, (· = 0)⟩⟩

/-- The coin: enabled where thread `0` is at a `chooseNat`, granted when that step returns `0`. -/
def coin : Fairness.Action (Cfg Exp State) := (FairChoices.choice ()).action

/-! ## The program -/

/-- `rec wait _ := if chooseNat = 0 then () else wait ()`. -/
def waitZero : Val := hl_val(rec wait _ := if chooseNat() = #0 then #() else wait #())

/-- `λ _, waitZero (); waitZero (); let v := set xVal; v`. -/
def writer : Val :=
  hl_val(λ _, v(&waitZero) #(); v(&waitZero) #(); let v := v(&Flag.set) v(&xVal); v)

/-! ## The specifications -/

section Specs
variable {GF : WorldSig} [InvGS GF] [InvDomain GF] [ModelGS Unit GF] [HeapGS GF]

/-- `waitZero` by thread `0`, with the count `e` of the coin and fuel `μ` of each obligation of
its bill: it returns with the count `e + 1`. -/
theorem waitZero_spec : ∃ μ : Measure, ∀ (G : OblIds) (ℓ : Layer) (C : List ECtxItem)
    (e : Nat),
    ⊢@{IProp GF} l{{{ threadExpr 0 C hl(v(&waitZero) #()) ∗ thCarriers 0 G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓ μ) ∗ Fair.count () e }}}
        hl(v(&waitZero) #()) @ 0
      l{{{ RET hl_val(#()); threadExpr 0 C hl(#()) ∗ thCarriers 0 G ∗
        Fair.count () (e + 1) }}} := by
  refine ⟨4 * ▽ + 4, fun G ℓ C e => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, Hc⟩ HΦ
  icases (Obl.fuel_add_set G ℓ (4 * ▽) 4).mp $$ HF with ⟨HFw, HF⟩
  imod Fair.wit_alloc_of_count ⊤ () e $$ Hc with ⟨%k, Hc, #Hw⟩
  icases Fair.fuels_init k () e $$ Hw with ⟨%α, HP⟩
  imod Fair.fuels_add_map k α ∅ G ℓ 4 $$ HP HFw with HP
  rw [OblMap.empty_union]
  imod Fair.fuels_ind k α _
    iprop(Fair.count () e -∗ threadExpr 0 C hl(v(&waitZero) #()) -∗ thCarriers 0 G -∗
      ([∗set] g ∈ G, Obl.fuel g ℓ 4) -∗
      (threadExpr 0 C hl(#()) ∗ thCarriers 0 G ∗ Fair.count () (e + 1) -∗
        Φ hl_val(#())) -∗
      lWP hl(v(&waitZero) #()) @ 0 {{ Φ }}) $$ [HP] with HP
  · isplitl []
    · imodintro
      iintro IH
      imodintro
      iintro Hc HT HG HF HΦ
      ihave HF := Obl.fuels_init G 4 ℓ $$ HF
      unfold waitZero
      lwp_step HT HG HF
      lwp_expr_simp
      lwp_bind hl(chooseNat()) HT
      icases Obl.fuels_add 1 2 G $$ HF with ⟨HF1, HF⟩
      iapply lwp_chooseNat_fair (f := ()) (k := k) rfl (fun _ _ => rfl)
        $$ [HT HG HF1 Hc]
      · iframe HT Hc Hw
        iapply stepPre_nil $$ HG HF1
      iintro %n ⟨HT, ⟨HG, -⟩, Hn⟩
      ihave HT := (threadExpr_fill 0 C _ _).mpr $$ HT
      lwp_expr_simp
      icases Hn with (⟨%hn, Hc⟩ | ⟨%hn, Hc, Hcr⟩)
      · obtain rfl : n = 0 := hn
        lwp_step HT HG HF
        rw [show (hl_val(#((0 : Nat) : Int)) == hl_val(#0)) = true from rfl]
        lwp_step HT HG HF
        iapply lwp_value'
        iapply HΦ
        iframe
      · imod IH $$ Hcr with ⟨Fs, HP⟩
        ihave Fs := (BigSepM.bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 lm.2) G
          (ℓ, (4 : Measure))).1 $$ Fs
        lwp_step HT HG HF
        rw [show (hl_val(#(n : Int)) == hl_val(#0)) = false by simp [show n ≠ 0 from hn]]
        lwp_step HT HG HF
        iapply HP $$ Hc HT HG Fs HΦ
    · iexact HP
  iapply HP $$ Hc HT HG HF HΦ

variable [FullDomain GF]

/-- The writer waits for `0` twice, then sets the flag, discharging its obligation `k`, and
returns. -/
theorem writer_spec : ∃ μ : Measure, ∀ (k kl : OblId) (e : Nat),
    ⊢@{IProp GF} l{{{ threadExpr 0 [] hl(v(&writer) #()) ∗ thActive 0 ∗ thKids 0 {k, kl} ∗
          thCarriers 0 {k, kl} ∗ ([∗set] g ∈ ({k, kl} : OblIds), Obl.fuel g 0 μ) ∗ ⌜k ≠ kl⌝ ∗
          oblKids k ∅ ∗ oblKids kl ∅ ∗ flagTk xLoc k ∗
            finallyI returnN kl 1 (exits vUnit @ 0) ∗
          isFlag xLoc k 0 ∗ Fair.count () e }}}
        hl(v(&writer) #()) @ 0
      l{{{ RET vUnit; threadExpr 0 [] hl(#()) ∗
        lwp.liftTerm 0 (fun _ _ => iprop(True)) vUnit }}} := by
  obtain ⟨μw, hw⟩ := waitZero_spec (GF := GF)
  obtain ⟨μs, hfs⟩ := Flag.set_thread_spec (GF := GF)
  refine ⟨7 + μw + μw + μs, fun k kl e => ?_⟩
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hk, Hkl, Htk, HFl, #Hflag, Hc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfs⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hw₂⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hw₁⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold writer xVal
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&waitZero) #()) HT
  iapply hw {k, kl} 0 _ e $$ [HT HG Hw₁ Hc]
  · iframe
  iintro ⟨HT, HG, Hc⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&waitZero) #()) HT
  iapply hw {k, kl} 0 _ (e + 1) $$ [HT HG Hw₂ Hc]
  · iframe
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #xLoc) HT
  iapply hfs 0 xLoc {k, kl} k 0 _ $$ [HT HK HG Hfs Hk Htk]
  · iframe
    isplitl
    · ipureintro
      simp
    · iexact Hflag
  iintro ⟨HT, HK, HG, -⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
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
  imod threadExpr_terminate_finally 0 ⊤ vUnit kl returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkl HFl with ⟨HT, #Hd⟩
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
      |={⊤}=>m ∃ μ₁ μ₂ : Measure, clientRes μ₁ μ₂ ∗
        (clientRes μ₁ μ₂ -∗ |={⊤}=>m
          lWP hl(v(&writer) #()) @ 0; ⊤ {{ lwp.liftTerm 0 clientPost }} ∗
          lWP hl(v(&reader) #()) @ 1; ⊤ {{ lwp.liftTerm 1 clientPost }}) := by
  obtain ⟨μ₁, hw⟩ := writer_spec (GF := GF)
  obtain ⟨μ₂, hr⟩ := FlagClient.reader_spec (GF := GF)
  iintro HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1 Hc
  imod Flag.isFlag_init ⊤ xLoc (.thread 0) ∅ ∅ 0 μ₁ $$ [] Hl HG0 HB0 with
    ⟨%k, -, HG0, HB0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod untilI_alloc (E := ⊤) (.thread 0) _ _ 0 μ₁ $$ [] HG0 HB0 with
    ⟨%kl₁, %hkl₁, HG0, HB0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %returnN %iprop(True) %(exits vUnit @ 0) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with U₁
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread 1) ∅ ∅ 1 μ₂ $$ [] HG1 HB1 with
    ⟨%kl₂, -, HG1, HB1, Hkl₂, Fkl₂, -, A₂⟩
  · iapply Par.le_thread
  imod A₂ $$ %⊤ %returnN %iprop(True) %(exits v1 @ 1) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with U₂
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
  isplitl [HT0 HA0 HG0 HB0 Hk Hkl₁ Htk HF₁ Fs Hc]
  · iapply hw k kl₁ 0 $$ [HT0 HA0 HG0 HB0 Fs Hk Hkl₁ Htk HF₁ Hc]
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

/-! ## Adequacy -/

/-- The initial pool: the writer (thread `0`) and the reader (thread `1`). -/
abbrev tp0 : ThreadPool Exp := [hl(v(&writer) #()), hl(v(&reader) #())]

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
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, Hl, -, HT⟩
  letI : HeapGS (ExFairGF Unit) := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), clientPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG Hc
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0, 1] from rfl]
  icases BigSepL.bigSepL_cons.mp $$ HG with ⟨⟨HA0, HG0, HB0⟩, HG⟩
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA1, HG1, HB1⟩
  icases BigSepL.bigSepL_cons.mp $$ HT with ⟨HT0, HT⟩
  ihave HT1 := BigSepL.bigSepL_singleton.mp $$ HT
  icases (BigSepM.bigSepM_insert (LawfulPartialMap.get?_empty _)).mp $$ Hl with ⟨Hl, -⟩
  ihave Hc := (Fair.counts_const () 0).1 $$ Hc
  imod pre $$ HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1 Hc with ⟨%μ₁, %μ₂, HP, Hwp⟩
  imodintro
  iexists _, ⟨clientRes μ₁ μ₂, HasRank.fits⟩
  isplitr
  · iapply FlagClient.guar_clientRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with ⟨W0, W1⟩
  imodintro
  iapply BigSepL.bigSepL_cons.mpr
  iframe W0
  iapply BigSepL.bigSepL_singleton.mpr
  iexact W1

end Lantana.HeapLang.Examples.Coin
