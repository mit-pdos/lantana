/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.BaseLemmas
public import Lantana.Trace.CrashRegistry

/-! # ToyMach: the crash registry of an era

Each era is a group of the crash registry (`Lantana.Trace.CrashRegistry`): its three threads
are the members, and the power thread, which cuts them all, is the killer.  The era's group
(`eraSpec g`) has two kinds of promise (`Promise`): the primary's, that the flag is stored
(`FlagStored`), and the secondary's, that it halts (`SecHalted`); each reads "or the era is
over".  The secondary waits on the first while it owes the second, so the first is at the lower
layer.  The link says that while the secondary has not halted, its promise is registered; the
dead state is that the era is over (`eraOver g`).  The guarantees of the link and of the dead
state are those of `hartHalted` and of `eraOver` against the state interpretation.  An era that
is over guarantees the goal of every promise (`guar_eraOver_goal`), a snapshot of the era's
stores that holds the flag the goal of the flag's (`guar_storesSnap_flagStored`), and the record
of the halted secondary the goal of the secondary's (`guar_hartHalted_secHalts`).  A snapshot of
the bytes an era has emitted guarantees that, while the era is live, they begin with it, or that
the era is over (`guar_outSnap`).

A hart holds of its promise `eraPromise`: the records of its children, of the promise and of the
promise's children, the persistent part of the promise, its layer and a reserve of its fuel.

The power-on on the registry (`wpPower_on_era`): in the model update after the step, the era's
registry is started from the forked threads' nodes, with a promise under each hart that joins
the hart's bill (`eraRegistry_start`), and the forked threads' weakest preconditions are at
their own thread ids, with their bills.  A model update here is at the registry's interpretation
of the temporal layer, `regTemporalInterp`, as the registry's operations are.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Lantana.TrSpec
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## The readings -/

/-- The secondary of generation `g`, thread `3 * g + 2`, has halted. -/
def SecHalted (g : Nat) (tp : ThreadPool Expr) : Prop :=
  tp[3 * g + 2]? = some (Expr.hart g .secondary .halt)

/-- Era `g` is live and its stores begin with the reset value and the flag. -/
def FlagStored (g : Nat) (σ : State) : Prop := σ.Live g ∧ [0, 1] <+: σ.m.stores

/-- The namespace of the eras' crash registries: era `g`'s is `eraRegN.@g`. -/
def eraRegN : Namespace := toyN.@"reg"

/-- The readings of era `g`'s group: the left sides `True`; the goals, the flag stored and the
secondary halted, each or the era over; the link, the secondary halted or its promise
registered; the dead state, the era over. -/
def eraReadings {GF : BundledGFunctors} (g : Nat) :
    CrashRegistry.Readings Expr State Event (GF := GF) Promise where
  left _ := TrSpec.true
  goal t := match t with
    | .flagStored => TrSpec.state fun σ _ => FlagStored g σ ∨ g < σ.gen
    | .secHalts => TrSpec.state fun σ tp => SecHalted g tp ∨ g < σ.gen
  linkSpec tags := TrSpec.state fun _ tp =>
    SecHalted g tp ∨ ∃ k, get? tags k = some Promise.secHalts
  deadSpec := TrSpec.state fun σ _ => g < σ.gen

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-- The generation is past an era that is over. -/
theorem stateInterp_eraOver {g : Nat} {σ : State} {es : List Event} {tp : ThreadPool Expr} :
    stateInterp σ es tp ∗ eraOver g ⊢@{IProp GF} ⌜g < σ.gen⌝ := by
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Ho⟩
  icases stateMirrors_eraOver $$ Hm Ho with ⟨%h, -⟩
  ipureintro
  exact h

/-! ## The era's group -/

/-- The group of era `g`: tags `Promise`, with the readings `eraReadings g`, at the layers `0`
and `1`; the link, while the secondary has not halted, its promise is registered; the dead
state, the era is over. -/
def eraSpec (g : Nat) : CrashRegistry.Spec Expr State Event (GF := GF) Promise where
  toReadings := eraReadings g
  N := eraRegN.@g
  layer t := match t with
    | .flagStored => 0
    | .secHalts => 1
  link tags := iprop(⌜∃ k, get? tags k = some Promise.secHalts⌝ ∨
    hartHalted (3 * g + 2) g .secondary)
  guar_link _ := by
    dsimp only [eraReadings]
    refine guar_state _ _ fun _ _ _ => ?_
    iintro ⟨Hs, %h | #Hh⟩
    · ipureintro
      exact .inr h
    · ihave %h := hartHalted_lookup $$ Hs Hh
      ipureintro
      exact .inl h
  dead := eraOver g
  guar_dead := by
    dsimp only [eraReadings]
    exact guar_state _ _ fun _ _ _ => stateInterp_eraOver

/-- Every formula guarantees the left reading of a promise of the era. -/
theorem guar_eraSpec_left (g : Nat) (t : Promise) (P : IProp GF) :
    ⊢ P ⊨ₜ (eraSpec g).left t :=
  guar_true

/-- The link holds while the secondary's promise is registered. -/
theorem eraSpec_link_of_get? {g : Nat} {tags : OblMap Promise} {k : OblId}
    (h : get? tags k = some .secHalts) : ⊢@{IProp GF} (eraSpec g).link tags :=
  (pure_intro ⟨k, h⟩).trans or_intro_l

/-- The link holds once the secondary has halted. -/
theorem eraSpec_link_of_hartHalted {g : Nat} {tags : OblMap Promise} :
    hartHalted (3 * g + 2) g .secondary ⊢@{IProp GF} (eraSpec g).link tags :=
  or_intro_r

/-- An era that is over guarantees the goal of each of its promises. -/
theorem guar_eraOver_goal (g : Nat) (t : Promise) :
    ⊢@{IProp GF} eraOver g ⊨ₜ (eraSpec g).goal t := by
  cases t
  · change ⊢ eraOver g ⊨ₜ TrSpec.state fun σ _ => FlagStored g σ ∨ g < σ.gen
    refine guar_state _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h
  · change ⊢ eraOver g ⊨ₜ TrSpec.state fun (σ : State) tp => SecHalted g tp ∨ g < σ.gen
    refine guar_state _ _ fun σ es tp => ?_
    iintro H
    ihave %h := stateInterp_eraOver $$ H
    ipureintro
    exact .inr h

/-- The record of the halted secondary guarantees the goal of the secondary's promise. -/
theorem guar_hartHalted_secHalts (g : Nat) :
    ⊢@{IProp GF} hartHalted (3 * g + 2) g .secondary ⊨ₜ (eraSpec g).goal .secHalts := by
  change ⊢ _ ⊨ₜ TrSpec.state fun (σ : State) tp => SecHalted g tp ∨ g < σ.gen
  refine guar_state _ _ fun σ es tp => ?_
  iintro ⟨Hs, #Hh⟩
  ihave %h := hartHalted_lookup $$ Hs Hh
  ipureintro
  exact .inl h

/-- A snapshot of an era's stores that holds the flag guarantees the goal of the flag's
promise. -/
theorem guar_storesSnap_flagStored (g : Nat) (γs : EraNames) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ storesSnap γs [0, 1]) ⊨ₜ
      (eraSpec g).goal .flagStored := by
  change ⊢ _ ⊨ₜ TrSpec.state fun σ _ => FlagStored g σ ∨ g < σ.gen
  refine guar_state _ _ fun σ es tp => ?_
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Hn, #Hs⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, -, -, -⟩
    iunfold eraMirror at Hμ
    icases Hμ with ⟨Hst, -, -⟩
    ihave %h := storesHalf_snap_prefix _ _ _ $$ Hst Hs
    ipureintro
    exact .inl ⟨hl, h⟩
  · ihave %h := stateMirrors_eraName $$ Hn Hm
    ipureintro
    exact .inr (lt_gen_of_not_live h hl)

/-- A snapshot of the bytes an era has emitted guarantees that, while the era is live, they begin
with the snapshot, or that the era is over. -/
theorem guar_outSnap (g : Nat) (γs : EraNames) (bs : List Nat) :
    ⊢@{IProp GF} iprop(eraName g γs ∗ outSnap γs bs) ⊨ₜ
      TrSpec.stateEvents fun σ es _ => (σ.Live g ∧ bs <+: openBytes es) ∨ g < σ.gen := by
  refine guar_stateEvents _ _ fun σ es tp => ?_
  rw [stateInterp_eq]
  iintro ⟨⟨-, Hm, -, -⟩, #Hn, #Hs⟩
  by_cases hl : σ.Live g
  · icases stateMirrors_live hl $$ Hn Hm with ⟨-, -, Ho, -⟩
    ihave %h := outVar_snap_prefix _ _ _ $$ Ho Hs
    ipureintro
    exact .inl ⟨hl, h⟩
  · ihave %h := stateMirrors_eraName $$ Hn Hm
    ipureintro
    exact .inr (lt_gen_of_not_live h hl)

/-! ## A hart's promise -/

/-- What a hart of era `g` at thread `j` holds of its promise `k` with tag `t` in the era's
registry `γr`: the records of its children, `{k}`, of the promise and of the promise's
children, none; the persistent part of the promise; its layer; and a reserve `μ` of its
fuel. -/
def eraPromise (γr : CrashRegistry.Names) (g : Nat) (j : ThreadId) (k : OblId) (t : Promise)
    (μ : Measure) : IProp GF :=
  iprop(CrashRegistry.kids γr (.thread j) {k} ∗ CrashRegistry.own γr k t (.thread j) ∗
    CrashRegistry.kids γr (.obl k) ∅ ∗
    (∃ P Q, CrashRegistry.promisePers (eraSpec g) k t P Q) ∗
    Wit.layer k ((eraSpec (GF := GF) g).layer t) ∗
    Obl.fuel k ((eraSpec (GF := GF) g).layer t) μ)

/-! ## The start of an era's registry -/

/-- A promise with tag `t` made under hart `j`, a member of the opened registry with no
children, with the formulas `True` and `eraOver g`: the obligation joins the hart's bill, with
a reserve `μ` of its fuel. -/
theorem eraPromise_create {γr : CrashRegistry.Names} {tags : OblMap Promise} {g : Nat}
    {j : ThreadId} {E : CoPset} (t : Promise) (μ : Measure) :
    CrashRegistry.opened (eraSpec g) γr tags ⊢@{IProp GF}
      CrashRegistry.kids γr (.thread j) ∅ -∗ billIs j ∅ -∗
      |={E}=>m ∃ k, CrashRegistry.opened (eraSpec g) γr (insert tags k t) ∗
        eraPromise γr g j k t μ ∗ billIs j {k} := by
  iintro Ho Hk Hb
  icases CrashRegistry.promise_create_true (E := E) t (eraOver g) (guar_eraSpec_left g t _)
    $$ Ho Hk with ⟨Kp, Hcr⟩
  imod bill_obl_new (E := E) ((eraSpec g).layer t) μ $$ Hb Kp
    with ⟨%k, -, Hb, Kp, Kk, Oa, #W, Hf⟩
  imod Hcr $$ %k Kp Kk Oa W [] with ⟨%-, Ho, Hk, Hown, Hkk, #U⟩
  · inext
    iapply guar_eraOver_goal
  imodintro
  iexists k
  rw [show (∅ : OblIds).insert k = {k} from rfl]
  iframe Ho Hb
  unfold eraPromise
  iframe Hk Hown Hkk W Hf
  iexists iprop(True), eraOver g
  iexact U

/-- **The start of an era's registry**, in a model update: from the nodes of the era's three
threads and the harts' halves of the records of their empty bills, the registry of the group
whose members are the three threads, with a promise `flagStored` under the primary and a
promise `secHalts` under the secondary, each with a reserve `μ₁`, `μ₂` of its fuel and in its
hart's bill; the device's children's record; and the outer half of the record of the
members. -/
theorem eraRegistry_start (g : Nat) (μ₁ μ₂ : Measure) {E : CoPset} :
    ([∗list] j ∈ [3 * g + 1, 3 * g + 2, 3 * g + 3], thActive j ∗ thKids j ∅) ⊢@{IProp GF}
      billIs (3 * g + 1) ∅ -∗ billIs (3 * g + 2) ∅ -∗
      |={E}=>m ∃ γr k₁ k₂, CrashRegistry.registry (eraSpec g) γr ∗
        CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] ∗
        eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ ∗
        eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ ∗
        CrashRegistry.kids γr (.thread (3 * g + 3)) ∅ ∗
        billIs (3 * g + 1) {k₁} ∗ billIs (3 * g + 2) {k₂} := by
  iintro Hn Hb₁ Hb₂
  imod CrashRegistry.alloc (S := eraSpec g) _ $$ Hn with ⟨%γr, Ho, Hm, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₁, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₂, Hks⟩
  icases BigSepL.bigSepL_cons.mp $$ Hks with ⟨Hk₃, -⟩
  imod eraPromise_create (E := E) .flagStored μ₁ $$ Ho Hk₁ Hb₁ with ⟨%k₁, Ho, Hp₁, Hb₁⟩
  imod eraPromise_create (E := E) .secHalts μ₂ $$ Ho Hk₂ Hb₂ with ⟨%k₂, Ho, Hp₂, Hb₂⟩
  imod CrashRegistry.register (E := E) $$ Ho [] with #R
  · iapply eraSpec_link_of_get? (get?_insert_eq rfl)
  imodintro
  iexists γr, k₁, k₂
  iframe R Hm Hp₁ Hp₂ Hk₃ Hb₁ Hb₂

/-! ## The power-on -/

/-- **The power thread at a power-on, with the era's registry**: as `wpPower_on_at`, and in the
model update after the step, the registry of era `g` is started (`eraRegistry_start`); the
caller, given the certificate of era `g` with new names `γs`, the other halves of the era's
mirrors at the reset machine and of its bytes, none yet, the power mirror on, the registry `γr`,
the outer half of the record of its members, each hart's promise `k₁`, `k₂` with the reserves
`μ₁`, `μ₂`, and the device's children's record, gives the weakest preconditions of the three
forked threads at their thread ids, at the counts zero and with their bills, and of the power
thread, under a model update that restores the mask. -/
theorem wpPower_on_era (i : ThreadId) (g : Nat) (μ₁ μ₂ : Measure) :
    powerVar g false ⊢@{IProp GF}
      (∀ es, ⌜Eras es g false⌝ -∗ eventsVar es ={⊤,∅}=∗
        ▷ (£ 1 ={∅}=∗ eventsVar (es ++ [.powerOn]) ∗
          ∀ γs γr k₁ k₂, isEra g γs -∗ eraMirror γs MState.reset -∗ outVar γs [] -∗
            powerVar g true -∗ CrashRegistry.registry (eraSpec g) γr -∗
            CrashRegistry.members γr [3 * g + 1, 3 * g + 2, 3 * g + 3] -∗
            eraPromise γr g (3 * g + 1) k₁ .flagStored μ₁ -∗
            eraPromise γr g (3 * g + 2) k₂ .secHalts μ₂ -∗
            CrashRegistry.kids γr (.thread (3 * g + 3)) ∅ -∗
            |={∅,⊤}=>m (wpHartAt γs g .primary (3 * g + 1) (fun _ => 0) {k₁} primaryProg ∗
              wpHartAt γs g .secondary (3 * g + 2) (fun _ => 0) {k₂} secondaryProg ∗
              wpDevAt γs g (3 * g + 3) (fun _ => 0) ∅ .top ∗ wpPower i))) -∗
      wpPower i := by
  iintro Hp H
  unfold wpPower
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es %tp %_ %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  icases stateMirrors_powerOn $$ Hp Hm with ⟨%⟨rfl, hp⟩, He, Hm⟩
  icases ledger_acc_power hi $$ Hl with ⟨HG, Hl⟩
  have heras : Eras es σ.gen false := hp ▸ hS.eras
  imod H $$ %es %heras He with H
  imodintro
  isplitr
  · ipureintro
    exact reducible_power
  iintro %es' %e₂ %σ₂ %efs %hstep
  have hstep' := hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_power_iff_of_pow_eq_false hp).1 hstep
  imod Fair.countsOn_false (GF := GF) (fun _ : Idx => 0) with Hc
  imodintro
  iexists ∅, ∅
  iframe HG
  isplitr
  · ileft
    isplitr
    · iapply Obl.fuels_empty
    · ipureintro
      rfl
  iexists ∅, ∅, (fun _ : Idx => False), (fun _ => 0)
  iframe Hc
  isplitr
  · ipureintro
    exact fun f hf hen => power_not_enabled hi f hf hen
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - Hforks
  iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
  iapply alc_later.mpr
  iapply alc_intro
  inext
  iintro Hcr
  imod H $$ Hcr with ⟨He, H⟩
  imod Hm $$ He with ⟨%γs, #Hn, Hμ, Ho, Hp, Hm⟩
  have hlen := hS.shape.length_of_pow_eq_false hp
  icases forks_split tp.length (powerFork σ.gen).length $$ Hforks with ⟨Hnodes, HGs⟩
  have hla := ledger_append (GF := GF) (tp.set i Expr.power) (powerFork σ.gen) (by simp [powerFork])
  rw [List.length_set] at hla
  imod hla $$ [Hl HG HGs] with ⟨Hl, Hcs⟩
  · iframe HGs
    iapply Hl $$ HG
  imodintro
  simp only [fill_eq]
  rw [stateInterp_eq]
  isplitl [Hm Hl Hh]
  · isplitr
    · ipureintro
      exact hS.step hi hstep'
    iframe Hm Hl
    iapply haltedMirror_step hi hstep' $$ Hh
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (Shape.crashed_powerOn_eq hi hp hstep' hS.shape)
  rw [show List.range (powerFork σ.gen).length = [0, 1, 2] from rfl]
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₁, Hb₁⟩, Hcs⟩
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₂, Hb₂⟩, Hcs⟩
  icases BigSepL.bigSepL_cons.mp $$ Hcs with ⟨⟨Hc₃, Hb₃⟩, -⟩
  rw [hlen, show List.range' (3 * σ.gen + 1) (powerFork σ.gen).length =
    [3 * σ.gen + 1, 3 * σ.gen + 2, 3 * σ.gen + 3] from rfl]
  imod eraRegistry_start σ.gen μ₁ μ₂ $$ Hnodes Hb₁ Hb₂
    with ⟨%γr, %k₁, %k₂, #R, Hmem, Hp₁, Hp₂, Hk₃, Hb₁, Hb₂⟩
  ihave #Hera : isEra σ.gen γs $$ [Hn]
  · iunfold isEra
    iexact Hn
  imod H $$ %γs %γr %k₁ %k₂ Hera Hμ Ho Hp R Hmem Hp₁ Hp₂ Hk₃ with ⟨Hw₁, Hw₂, Hd, Hw⟩
  imodintro
  iframe Hw
  simp only [powerFork]
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hw₁ Hc₁ Hb₁]
  · iapply wpHartAt_lwp $$ Hera Hc₁ Hb₁ Hw₁
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hw₂ Hc₂ Hb₂]
  · iapply wpHartAt_lwp $$ Hera Hc₂ Hb₂ Hw₂
  iapply BigSepL.bigSepL_cons.mpr
  isplitl [Hd Hc₃ Hb₃]
  · iapply wpDevAt_lwp $$ Hera Hc₃ Hb₃ Hd
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

end Lantana.ToyMach
