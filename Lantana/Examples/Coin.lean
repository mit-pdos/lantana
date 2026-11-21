/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.FlagClient

/-! # A thread that waits for a fair coin

The coin of thread `0` (`coin`: a `chooseNat`, granted when it returns `0`) is the program's one
fairness assumption (`coinAssumptions`).  `lwp_flip` is the rule of a flip, `waitZero` flips until
`0` (`waitZero_spec`), and the client of the flag whose writer waits for `0` twice before it sets
the flag satisfies `FlagClient.rClient` under fair scheduling and the coin's strong fairness
(`adequacy`).  See `docs/fairness.md`. -/

@[expose] public noncomputable section

namespace Lantana.Examples.Coin

open Iris Iris.BI Iris.Std Lantana Lantana.HeapLang Lantana.Language
open Iris.ProgramLogic (fill EctxLanguage EvContext)
open Lantana.Examples.Flag (flagTk isFlag v0 v1)
open Lantana.Examples.FlagClient (xLoc xVal reader vUnit writerReturnN clientRes clientPost
  rClient gClient σ0)
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The coin -/

/-- The coin of thread `0`: enabled where the thread is at a `chooseNat`, granted when that
step returns `0`. -/
def coin : Fairness.Action (Cfg Exp State) where
  enabled c := ∃ K, c.1[0]? = some (fill K .chooseNat)
  grant c c' := ∃ K, c.1[0]? = some (fill K .chooseNat) ∧
    c'.1[0]? = some (fill K (.ofVal (.lit (.int 0))))

/-- The program's fairness assumptions: the strong fairness of the coin. -/
local instance coinAssumptions : ChoiceAssumptions Unit :=
  .ofGrantedChooseNat (fun _ => coin.strong) fun _ _ _ _ ⟨K, h₁, h₂⟩ => ⟨0, K, 0, h₁, h₂⟩

/-- A flip of thread `0` is an attempt of the coin, granted when it returns `0`. -/
theorem move_flip {tp : ThreadPool Exp} {K : List ECtxItem} {σ₁ σ₂ : State} (n : Nat)
    (hi : tp[0]? = some (fill K .chooseNat)) :
    Fairness.Assumptions.move (tp, σ₁) (tp.set 0 (fill K (.val (.lit (.int n)))), σ₂) () =
      if n = 0 then .reset else .drop := by
  have hlt : 0 < tp.length := (List.getElem?_eq_some_iff.mp hi).1
  have hset : (tp.set 0 (fill K (.val (.lit (.int n)))))[0]? =
      some (fill K (.val (.lit (.int n)))) := by
    simp [hlt]
  split
  · subst n
    exact Fairness.FairnessAssumption.counterMove_eq_reset_iff.2 ⟨⟨K, hi⟩, K, hi, hset⟩
  · next hn =>
    refine Fairness.FairnessAssumption.counterMove_eq_drop_iff.2 ⟨⟨K, hi⟩, ?_⟩
    rintro ⟨K', hK', h₀⟩
    obtain rfl : K' = K := ctx_eq_of_primStep
      (EctxLanguage.primStep_of_baseStep (obs := []) (BaseStep.chooseNatS 0 σ₁)) hK' hi
    have h := EvContext.fill_inj (Option.some.inj (hset.symm.trans h₀))
    simp only [Exp.ofVal, Exp.val.injEq, Val.lit.injEq, BaseLit.int.injEq,
      Int.natCast_eq_zero] at h
    exact hn h

/-! ## The program -/

/-- `rec wait _ := if chooseNat = 0 then () else wait ()`. -/
def waitZero : Val := hl_val(rec wait _ := if chooseNat() = #0 then #() else wait #())

/-- `λ _, waitZero (); waitZero (); let v := set xVal; v`. -/
def writer : Val :=
  hl_val(λ _, v(&waitZero) #(); v(&waitZero) #(); let v := v(&Flag.set) v(&xVal); v)

/-! ## The specifications -/

section Specs
variable {GF : BundledGFunctors} [ModelGS Unit GF] [HeapGS GF]
variable {s : Stuckness} {E : CoPset} {C : List ECtxItem} {G R : Oids} {o : Fuel}

/-- A flip by thread `0` with the count `e` of the coin and a witness `k` of the coin allocated
at `e`: at `0` the count goes up, otherwise the witness gets a credit. -/
theorem lwp_flip {e : Nat} {k : Oid} :
    ⊢@{IProp GF} l{{{ threadExpr 0 C .chooseNat ∗ stepPre 0 G R ∗ Fair.count () e ∗
          Fair.wit k () e }}}
        Exp.chooseNat @ s; 0; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr 0 C (.val (.lit (.int n))) ∗
        stepPost 0 G R o ∗
        (⌜n = 0⌝ ∗ Fair.count () (e + 1) ∨ ⌜n ≠ 0⌝ ∗ Fair.count () e ∗ Fair.cred k 1) }}} := by
  iintro %Φ !> ⟨HT, Hpre, Hc, #Hw⟩ HΦ
  iapply lwp_heap_step_gen (o := o) rfl (Fair.single () e) {k}
    (fun v mv => ∃ n : Nat, v = .lit (.int n) ∧ mv () = if n = 0 then .reset else .drop)
    (fun K tp σ₁ v σ₂ hi hb => by
      cases hb with
      | chooseNatS n => exact ⟨n, rfl, move_flip n hi⟩)
    (fun _ _ _ f _ => by cases f; simp [Fair.single_self])
    iprop(emp) (fun _ => iprop(emp))
  · intro σ₁
    iintro ⟨Hh, -⟩
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .chooseNatS 0 σ₁⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next n =>
    imodintro
    isplitr
    · ipureintro; trivial
    iexists .lit (.int n)
    isplitr
    · ipureintro; trivial
    iframe Hh
  iframe HT Hpre Hc
  isplitr
  · iapply BigSepS.bigSepS_singleton.2
    iexists (), e
    iexact Hw
  isplitr
  · iempintro
  iintro %v %mv %⟨n, rfl, hmv⟩ ⟨HT, Hpost, Hc, HO, -⟩
  icases (Fair.counts_map_single (GF := GF) mv () e).mp $$ Hc with Hc
  icases BigSepS.bigSepS_singleton.1 $$ HO with ⟨%f, %e', #Hw', HO⟩
  icases Fair.wit_agree k () f e e' $$ Hw Hw' with %⟨rfl, rfl⟩
  rw [hmv]
  iapply HΦ $$ %n
  iframe HT Hpost
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte]
    ileft
    iframe Hc
  · simp only [hn, ↓reduceIte, reduceCtorEq]
    iright
    icases HO with (Hcr | #Hg)
    · iframe Hc Hcr
      ipureintro
      exact hn
    · iexfalso
      iapply Fair.count_granted_succ_false () e $$ [$Hc $Hg]

omit [HeapGS GF] in
/-- Collecting the fuels `F'` in the package of the fairness witness `k`, each `(ℓ, μ)` given as
fuel `μ * ▽` at the layer `ℓ`. -/
private theorem fuels_add_map (k : Oid) (α : Fuel) (F F' : OidMap (Layer × Measure)) :
    Fair.fuels (GF := GF) k α F ⊢ ([∗map] g ↦ lm ∈ F', Obl.fuel g lm.1 (lm.2 * ▽)) ==∗
      Fair.fuels k α (F ∪ F') := by
  induction F' using LawfulFiniteMap.induction_on with
  | hemp =>
    rw [OidMap.union_empty]
    iintro W -
    imodintro
    iexact W
  | hins g x F' hg ih =>
    rw [show F ∪ PartialMap.insert F' g x = (F ∪ F').insert g x by
      rw [← OidMap.insert_eq, OidMap.union_insert]]
    iintro W Fs
    icases (BigSepM.bigSepM_insert hg).1 $$ Fs with ⟨Ff, Fs⟩
    imod ih $$ W Fs with W
    iapply Fair.fuels_add k α (F ∪ F') g x.1 x.2 $$ W Ff

/-- The laps of `waitZero` by thread `0`, with the witness `k` of the coin and four units of fuel
of each obligation of the bill `G` in its package. -/
private theorem waitZero_laps (lc : Fuel) (G : Oids) (ℓ : Layer) (C : List ECtxItem) (e : Nat)
    (k : Oid) (Φ : Val → IProp GF) (α : Fuel) :
    Fair.wit k () e ∗ Fair.fuels k α (FiniteMap.ofSet (ℓ, (4 : Measure)) G) ∗ Fair.count () e ∗
      threadExpr 0 C hl(v(&waitZero) #()) ∗ thCarriers 0 G ∗ ([∗set] g ∈ G, Obl.fuel g ℓ 4) ∗
      (threadExpr 0 C hl(#()) ∗ £ₒ lc ∗ thCarriers 0 G ∗ Fair.count () (e + 1) -∗
        Φ hl_val(#()))
      ⊢ lWP hl(v(&waitZero) #()) @ 0 {{ Φ }} := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
  iintro ⟨#Hw, HP, Hc, HT, HG, HF, HΦ⟩
  ihave HF := Obl.fuels_init G 4 ℓ $$ HF
  unfold waitZero
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(chooseNat()) HT
  icases Obl.fuels_add 1 2 G $$ HF with ⟨HF1, HF⟩
  iapply lwp_flip (o := 0) $$ [HT HG HF1 Hc]
  · iframe HT Hc Hw
    iapply stepPre_nil $$ HG HF1
  iintro %n ⟨HT, ⟨-, HG, -⟩, Hn⟩
  ihave HT := (threadExpr_fill 0 C _ _).mpr $$ HT
  lwp_expr_simp
  icases Hn with (⟨%hn, Hc⟩ | ⟨%hn, Hc, Hcr⟩)
  · subst hn
    lwp_step HT HG HF
    rw [show (hl_val(#((0 : Nat) : Int)) == hl_val(#0)) = true from rfl]
    lwp_step HT HG HF with Hlc : lc
    iapply lwp_value'
    iapply HΦ
    iframe
  · imod Fair.fuels_decr k α _ $$ HP Hcr with ⟨%α₀, %hα, HP, Fs⟩
    ihave Fs := (BigSepM.bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 lm.2) G
      (ℓ, (4 : Measure))).1 $$ Fs
    lwp_step HT HG HF
    rw [show (hl_val(#(n : Int)) == hl_val(#0)) = false by simp [hn]]
    lwp_step HT HG HF
    rw [← waitZero.eq_1]
    iapply IH α₀ hα
    iframe
    iexact Hw

/-- `waitZero` by thread `0`, with the count `e` of the coin and fuel `μ` of each obligation of
its bill: it returns with the count `e + 1`. -/
theorem waitZero_spec : ∃ μ : Measure, ∀ (lc : Fuel) (G : Oids) (ℓ : Layer) (C : List ECtxItem)
    (e : Nat),
    ⊢@{IProp GF} l{{{ threadExpr 0 C hl(v(&waitZero) #()) ∗ thCarriers 0 G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓ μ) ∗ Fair.count () e }}}
        hl(v(&waitZero) #()) @ 0
      l{{{ RET hl_val(#()); threadExpr 0 C hl(#()) ∗ £ₒ lc ∗ thCarriers 0 G ∗
        Fair.count () (e + 1) }}} := by
  refine ⟨4 * ▽ + 4, fun lc G ℓ C e => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, Hc⟩ HΦ
  icases (Obl.fuel_add_set G ℓ (4 * ▽) 4).mp $$ HF with ⟨HFw, HF⟩
  ihave #Hg := Fair.counts_granted (Fair.single_self () e) $$ Hc
  imod Fair.alloc (Expr := Exp) (State := State) ⊤ () e $$ Hg
    with ⟨%k, %e', %α, %he, #Hw, HP⟩
  icases Fair.wit_counts_le (Fair.single_self () e) $$ [$Hw $Hc] with %hle
  obtain rfl : e = e' := Nat.le_antisymm he hle
  imod fuels_add_map k α ∅ (FiniteMap.ofSet (ℓ, (4 : Measure)) G) $$ HP [HFw] with HP
  · iapply (BigSepM.bigSepM_ofSet (fun g lm => Obl.fuel g lm.1 (lm.2 * ▽)) G
      (ℓ, (4 : Measure))).2
    iexact HFw
  rw [OidMap.empty_union]
  iapply waitZero_laps lc G ℓ C e k Φ α
  iframe
  iexact Hw

/-- The writer waits for `0` twice, then sets the flag, discharging its obligation `k`, and
returns. -/
theorem writer_spec : ∃ μ : Measure, ∀ (k kl : Oid) (e : Nat),
    ⊢@{IProp GF} l{{{ threadExpr 0 [] hl(v(&writer) #()) ∗ thActive 0 ∗ thKids 0 {k, kl} ∗
          thCarriers 0 {k, kl} ∗ ([∗set] g ∈ ({k, kl} : Oids), Obl.fuel g 0 μ) ∗ ⌜k ≠ kl⌝ ∗
          oblKids k ∅ ∗ oblKids kl ∅ ∗ flagTk xLoc k ∗
            finallyI writerReturnN kl 1 (exits vUnit @ 0) ∗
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
  iapply hw 0 {k, kl} 0 _ e $$ [HT HG Hw₁ Hc]
  · iframe
  iintro ⟨HT, -, HG, Hc⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&waitZero) #()) HT
  iapply hw 0 {k, kl} 0 _ (e + 1) $$ [HT HG Hw₂ Hc]
  · iframe
  iintro ⟨HT, -, HG, -⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #xLoc) HT
  iapply hfs 1 0 xLoc {k, kl} k 0 _ $$ [HT HK HG Hfs Hk Htk]
  · iframe
    isplitl
    · ipureintro
      simp
    · iexact Hflag
  iintro ⟨HT, Hlc, HK, HG, -⟩
  ihave HT := (threadExpr_fill 0 [] _ _).mpr $$ HT
  lwp_expr_simp
  have hdiff : ∀ z, z ∈ ({k, kl} : Oids).erase k ↔ z ∈ ({kl} : Oids) := by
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
  imod A₁ $$ %⊤ %writerReturnN %iprop(True) %(exits vUnit @ 0) [] with U₁
  · inext
    ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread 1) ∅ ∅ 1 μ₂ $$ [] HG1 HB1 with
    ⟨%kl₂, -, HG1, HB1, Hkl₂, Fkl₂, -, A₂⟩
  · iapply Par.le_thread
  imod A₂ $$ %⊤ %writerReturnN %iprop(True) %(exits v1 @ 1) [] with U₂
  · inext
    ipureintro
    trivial
  have hne : k ≠ kl₁ := by
    rintro rfl
    exact hkl₁ Std.ExtTreeSet.mem_insert_self
  have h0 : ∀ z, z ∈ ((∅ : Oids).insert k).insert kl₁ ↔ z ∈ ({k, kl₁} : Oids) := by
    intro z
    simp
    grind
  have h1 : ∀ z, z ∈ (∅ : Oids).insert kl₂ ↔ z ∈ ({kl₂} : Oids) := by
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
theorem adequacy (τ : Trace (Cfg Exp State)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hcoin : coin.strongFair τ) (hpos : τ.pos = 0) (hinit : τ.seq 0 = (tp0, σ0)) :
    rClient τ := by
  refine lwp_adequacy_temporal (GF := ExFairGF Unit) σ0 tp0 gClient rClient
    FlagClient.gClient_external_subset τ hbeh hfair
    (fun _ => Fairness.Action.holds_strong.2 hcoin) hpos hinit ?_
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
  ihave Hc := Fair.counts_congr (fun f => by cases f; exact (Fair.single_self () 0).symm) $$ Hc
  imod pre $$ HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1 Hc with ⟨%μ₁, %μ₂, HP, Hwp⟩
  imodintro
  iexists clientRes μ₁ μ₂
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

end Lantana.Examples.Coin
