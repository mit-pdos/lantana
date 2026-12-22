/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.FlagSpec
public import Lantana.HeapLang.Lib.Handoff
public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Standard

/-! # A client of the hand-off

The hand-off program of the paper (§5.2): the main thread allocates a cell `b`, forks a receiver
on it, makes a flag `x`, sends the task `set x` to the receiver and waits for the flag. The task
is the claim of `Flag.set` that the flag gives (`FlagSpec.set_known`), at layer `0`, below the
hand-off's layer `1`; the flag's obligation moves with it into the receiver's container. The
main thread holds two obligations at layer `2`, `kr`, the commitment to return `1`, and `kc`,
the commitment to make a flag and a hand-off, each stored as a finally. The specification, the
resources and their guarantee are stated over any flag (`FlagSpec`), so the client over the
stable flag (`Lantana.HeapLang.Examples.HandoffFlagStableClient`) reuses them, as it does the
guarantee on the runs, `gMain_of_isBehavior`.

## Main statements
`isTask_set`, `main_spec`, `main_pre`, `gMain_of_isBehavior`, `adequacy`, `safety_adequacy`,
`liveness_safety` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.HandoffClient
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Flag (isFlagTr)
open Lantana.HeapLang.Handoff (isHandoff handoffInvTrSpec handoffTr vNone)
open Lantana.HeapLang.Task (knownRuns isTask)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The program -/

/-- `λ _, let b := ref none; fork (receive b); let x := init (); send b set x;
let r := wait x; r`. -/
def main : Val :=
  hl_val(λ _,
    let b := ref(none());
    fork(v(&Handoff.receive) b);
    let x := v(&Flag.init) #();
    v(&Handoff.send) b v(&Flag.set) x;
    let r := v(&Flag.wait) x;
    r)

/-- The value `1`, which `main` returns. -/
abbrev v1 : Val := hl_val(#1)

/-- The namespace of the main thread's commitment to return. -/
abbrev returnN : Namespace := nroot.@"return"

/-- The namespace of the main thread's commitment to make a flag and a hand-off. -/
abbrev flagN : Namespace := nroot.@"handoff_client_flag"

/-! ## The task -/

section Task
variable {S : Sig} {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
  (F : FlagSpec S flagTr tokenTr)

/-- The task `set x` below any layer `ℓ > 0`, from the flag's token, the flag and its obligation
`k` without children: the claim of `Flag.set` (`F.set_known`) at layer `0`, the thread's children
framed and the obligation `k` among the children `K'` of its parent. -/
theorem isTask_set (x : Loc) (k : OblId) (ℓf ℓ : Layer) (h : 0 < ℓ) :
    F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf ⊢ isTask S.known ℓ Flag.set hl_val(#x) {k} := by
  obtain ⟨μ, hset⟩ := F.set_known
  refine Entails.trans ?_ (Task.isTask_intro (μ := μ) h)
  unfold knownRuns
  iintro H %D %p %K'
  ihave Hs := hset D x k ℓf p K'
  iapply Sig.known_consequence_triple (R := iprop(F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf))
    ?_ $$ H Hs
  intro G _ i
  iintro ⟨⟨Htk, Hkk, #Hflag⟩, HK, HD, HF, HP, %hK⟩
  imodintro
  iframe HD HF HP Hkk Htk Hflag
  isplitr
  · ipureintro
    exact hK _ (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
  iintro %v ⟨-, HD, HP, -⟩
  imodintro
  iframe HK HD
  iapply Par.kids_congr _ $$ HP
  intro z
  simp only [OblIds.mem_erase, Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_singleton]
  grind

end Task

/-! ## The specification -/

section Spec
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)} (F : FlagSpec S flagTr tokenTr)

/-- What the main thread commits to: a flag and a hand-off exist. -/
abbrev flagAndHandoff : S.Code :=
  code((∃ (x : Loc) (k : OblId) (ℓ : Layer), F.isFlag x k ℓ) ∗
    (∃ (b : Loc) (γ : GName) (ℓ : Layer), isHandoff b γ ℓ))

/-- `main` returns `1` and keeps the commitment `kc` to make a flag and a hand-off. Its steps are
paid by the bill `{kr, kc}` of the thread, whose children they are, with the fuel `μ` of each at
layer `2`; `kr` stays a child of the thread. The task is made at what is known. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    l{{ thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 2 μ) ∗
        thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗
        finallyI (Rank.succ F.level) flagN kc 1 (flagAndHandoff F) }}
      hl(v(&main) #()) @ S.known ; i ; ⊤
    l{{ RET v1; thCarriers i {kr} ∗ thKids i {kr} }} := by
  obtain ⟨μfi, hfi⟩ := F.init_spec
  obtain ⟨μfw, hfw⟩ := F.wait_spec
  obtain ⟨μhs, hhs⟩ := Handoff.send_spec (S := S)
  obtain ⟨μhr, hhr⟩ := Handoff.receive_spec (S := S)
  refine ⟨20 + μfi + μhs + μfw, fun i kr kc => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hne, Hkc, Hfc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfw⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hhs⟩
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold main
  lwp_pures
  lwp_alloc b with Hb
  lwp_pures
  imod Obl.new ⊤ (.thread i) {kr, kc} {kr, kc} 0 (((1 : Nat) : Measure) + (1 + μhr)) $$ [] HK HD
    with ⟨%gj, %hgj, HK, HD, Kgj, Agj, Fgj, #Wgj⟩
  · iapply Par.le_thread
  ieval (rewrite [← Qp.half_add_half 1]) at Hb
  icases Hb with ⟨Hb, Hb0⟩
  imod Handoff.isHandoff_initialize b 1 gj $$ Hb0 Kgj Wgj with ⟨%γ, #Hh, Gv⟩
  icases (Obl.fuel_add gj _ _ _).1 $$ Fgj with ⟨F1, Fgj⟩
  icases (Obl.fuel_add gj _ _ _).1 $$ Fgj with ⟨Fmv, Fhr⟩
  icases Obl.fuels_add_nat _ (m₁ := 1) (m₂ := 14) rfl $$ HF with ⟨HF1, HF⟩
  ihave HF1 := Obl.fuels_insert _ gj 0 _ $$ F1 HF1
  ihave Fmv := Obl.fuels_singleton gj 0 1 $$ Fmv
  lwp_fork {gj} $$ [Agj Fhr Gv]
  · iintro %j HTj HAj HKj HDj
    iapply Sig.glwp_mupd
    ihave Fhr := (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 0 μhr)).2 $$ Fhr
    lwp_apply hhr j b gj γ 1 $$ [$HKj $HDj $Fhr $Agj $Gv $Hh] with %v ⟨-, HKj, -⟩
    imod Th.terminate ⊤ j $$ HAj HKj with Hdone
    imodintro
    iapply lwp.liftTerm_of_done $$ Hdone
  case hK =>
    intro z hz
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  have hfork : ∀ z, z ∈ ({kr, kc} : OblIds).insert gj \ {gj} ↔ z ∈ ({kr, kc} : OblIds) := by
    intro z
    simp only [Iris.Std.LawfulSet.mem_diff, OblIds.mem_insert, OblIds.mem_pair,
      Iris.Std.LawfulSet.mem_singleton] at hgj ⊢
    grind
  ihave HD := Th.carriers_congr hfork $$ HD
  ihave HK := Par.kids_congr hfork $$ HK
  lwp_pures
  imod Obl.new ⊤ (.thread i) {kr, kc} {kr, kc} 1 (((2 : Nat) : Measure) + (μfi + μhs)) $$ [] HK HD
    with ⟨%g0, %hg0, HK, HD, Kg0, Ag0, Fg0, #Wg0⟩
  · iapply Par.le_thread
  icases (Obl.fuel_add g0 _ _ _).1 $$ Fg0 with ⟨F0, Fg0⟩
  icases (Obl.fuel_add g0 _ _ _).1 $$ Fg0 with ⟨F0fi, F0hs⟩
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μfi (Ordinal.zero_le _) $$ Hfi with Hfi
  imod Obl.fuel_layer_mono g0 (ℓ₁ := 0) μfi (Ordinal.zero_le _) $$ F0fi with F0fi
  ihave Hfi := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 μfi) hg0).2 $$ [$F0fi $Hfi]
  ihave Hle := Par.le_obl (ℓq := 1) g0 (Ordinal.le_refl _) $$ Wg0
  lwp_apply hfi i (({kr, kc} : OblIds).insert g0) 1 1 (.obl g0) ∅ ∅ $$ [$HD $Hfi $Hle $Kg0] with
    %x %k ⟨HT, HD, -, Kg0, -, Hkk, Fk, Htk, #Hflag⟩
  imod Level.finallyI_discharge_mupd (E := ⊤) (.thread i) (({kr, kc} : OblIds).insert g0)
    (by simp) $$ HK Hkc Hfc [] with ⟨-, HK, #Hdc⟩
  · isplitl
    · iexists x, k, 1
      iexact Hflag
    iexists b, γ, 1
    iexact Hh
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HD Hdc with HD
  have hkc : ∀ z, z ∈ (({kr, kc} : OblIds).insert g0).erase kc ↔
      z ∈ ({kr} : OblIds).insert g0 := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_insert, OblIds.mem_pair,
      Iris.Std.LawfulSet.mem_singleton] at hg0 ⊢
    grind
  have hkr : ({kr} : OblIds) ⊆ {kr, kc} := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    exact OblIds.mem_insert.2 (.inl hz)
  have hg0r : g0 ∉ ({kr} : OblIds) := fun h => hg0 (hkr _ h)
  ihave HD := Th.carriers_congr hkc $$ HD
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HF := Obl.fuels_subset _ hkr $$ HF
  icases Obl.fuels_add_nat _ (m₁ := 2) (m₂ := 10) rfl $$ HF with ⟨HF2, HF⟩
  ihave HF2 := Obl.fuels_insert _ g0 1 _ $$ F0 HF2
  lwp_pures
  ihave Hhs := BigSepS.bigSepS_subseteq hkr $$ Hhs
  imod Obl.fuel_layer_mono_set {kr} (ℓ₁ := 0) μhs (Ordinal.zero_le _) $$ Hhs with Hhs
  imod Obl.fuel_layer_mono g0 (ℓ₁ := 0) μhs (Ordinal.zero_le _) $$ F0hs with F0hs
  ihave Hhs := (OblIds.bigSepS_insert (Φ := fun g => Obl.fuel g 0 μhs) hg0r).2 $$ [$F0hs $Hhs]
  ihave Kg0 := Par.kids_congr (K' := {k}) (fun z => by simp) $$ Kg0
  ihave Fk := (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 1 1)).2 $$ Fk
  ihave Htask := isTask_set F x k 1 1 Ordinal.zero_lt_one $$ [$Htk $Hkk $Hflag]
  lwp_apply hhs S.known i (({kr} : OblIds).insert g0) b Flag.set hl_val(#x) (.obl g0) {k} {k} γ 1
    $$ [$HD $Hhs $Kg0 $Fk $Hb $Htask $Hh] with ⟨HT, HD, Kg0⟩
  · ipureintro
    exact fun _ h => h
  imod Obl.discharge_leaf ⊤ (.thread i) _ g0 (OblIds.mem_insert.2 (.inl rfl)) $$ HK [Kg0] Ag0
    with ⟨HK, #D0⟩
  · iapply Par.kids_congr _ $$ Kg0
    intro z
    simp
  imod Th.carriers_erase_discharged ⊤ i _ g0 $$ HD D0 with HD
  have hg0e : ∀ z, z ∈ (({kr} : OblIds).insert g0).erase g0 ↔ z ∈ ({kr} : OblIds) := fun z => by
    simp only [OblIds.mem_erase, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton] at hg0r ⊢
    grind
  ihave HD := Th.carriers_congr hg0e $$ HD
  ihave HK := Par.kids_congr hg0e $$ HK
  lwp_pures
  ihave Hfw := BigSepS.bigSepS_subseteq hkr $$ Hfw
  imod Obl.fuel_layer_mono_set {kr} (ℓ₁ := Ordinal.succ 1) (ℓ₂ := 2) μfw (Ordinal.le_of_eq rfl)
    $$ Hfw with Hfw
  lwp_apply hfw i {kr} x k 1 $$ [$HD $Hfw $Hflag] with ⟨HT, HD, -⟩
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK

/-- The commitments of the main thread `i`, `kr` to return `1` and `kc` to make a flag and a
hand-off, as finallys, with its bill, their fuel `μ` and its children. -/
def mainRes (i : ThreadId) (μ : Measure) : S.iProp :=
  iprop(∃ kr kc : OblId, finallyI 0 returnN kr 1 (exits v1 @ i) ∗
    finallyI (Rank.succ F.level) flagN kc 1 (flagAndHandoff F) ∗
    (thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 2 μ) ∗
      thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kr ∅ ∗ oblKids kc ∅))

end Spec

/-! ## The runs and the guarantee -/

/-- The main thread `i` returns `1`, and a flag is made that is always `0` until `1`, or `1`; in
particular, the receiver runs the task `set x`. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ ◇ₜ (∃ₜ x : Loc, isFlagTr x)

/-- Moreover, a hand-off cell is made that from then on always holds `NONE` or a task. -/
def rHandoff : TrProp (EventCfg Exp State Empty) := ◇ₜ (∃ₜ b : Loc, handoffTr b)

/-- What the commitments guarantee over a flag: eventually the main thread has returned `1`, and
eventually a flag and a hand-off exist, from the guarantees of the flag and of the hand-off; the
obligations and the resources do not show. -/
def gMain (flagTr : Loc → TrProp (EventCfg Exp State Empty)) (i : ThreadId) :
    TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v1)) ∧ₜ
    ◇ₜ ((∃ₜ x : Loc, flagTr x) ∧ₜ (∃ₜ b : Loc, □ₜ handoffInvTrSpec b)) ∧ₜ ⌜True⌝ₜ

theorem gMain_external_subset (i : ThreadId) :
    gMain Flag.flagTrSpec i ⊆ (rMain i ∧ₜ rHandoff) := by
  intro τ ⟨hr, ⟨m, hm, ⟨⟨x, hx⟩, ⟨b, hb⟩⟩, hbef⟩, _⟩
  exact ⟨⟨hr, m, hm, ⟨x, Flag.flagTrSpec_external_subset x _ hx⟩, hbef⟩,
    m, hm, ⟨b, Handoff.handoffInvTrSpec_handoffTr b _ hb⟩, hbef⟩

section Guarantee
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- Checked at the level above the finallys, the guarantees of the flag and of the hand-off at
the level of the content of their finally. -/
theorem guar_mainRes (F : FlagSpec S flagTr tokenTr) (i : ThreadId) (μ : Measure) :
    ⊢ mainRes F i μ ⊨ₜ[Rank.succ (Rank.succ F.level)] gMain flagTr i := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

end Guarantee

/-! ## The premise of the adequacy theorems -/

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #())]

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

section Main
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]
  {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}

/-- The premise of the main thread at the initial state, over any flag: the commitments are
allocated as finallys, their resource guarantees `gMain`, and from it the main thread runs
`main`, keeps both commitments and terminates with `1`. -/
theorem main_pre (F : FlagSpec S flagTr tokenTr) :
    threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] gMain flagTr 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v1⌝) }}) := by
  obtain ⟨μ, hmain⟩ := main_spec F
  iintro HT HA HK HD - -
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ 2 μ $$ [] HK HD with
    ⟨%kc, -, HK, HD, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %(Rank.succ F.level) %flagN %(flagAndHandoff F) with Hfc
  imod Level.finallyI_alloc (E := ⊤) (.thread 0) _ _ 2 μ $$ [] HK HD with
    ⟨%kr, %hkr, HK, HD, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %0 %returnN %code(exits v1 @ 0) with Hfr
  have hne : kr ≠ kc := fun h => hkr (h ▸ OblIds.mem_insert.2 (.inl rfl))
  imodintro
  iexists Rank.succ (Rank.succ F.level), mainRes F 0 μ
  isplitr
  · iapply guar_mainRes
  unfold mainRes
  isplitl [Hfr Hfc HD Fkc Fkr HK Hkr Hkc]
  · iexists kr, kc
    iframe Hfr Hfc HD HK Hkr Hkc
    isplitl
    · iapply (OblIds.bigSepS_insert hkr).2
      iframe Fkr
      iapply (BigSepS.bigSepS_singleton (Φ := fun g => Obl.fuel g 2 μ)).2 $$ Fkc
    ipureintro
    exact hne
  iintro ⟨%kr, %kc, Hfr, Hfc, HD, HF, HK, %hne, Hkr, Hkc⟩
  imodintro
  iapply Sig.glwp_mupd
  iapply hmain 0 kr kc [] $$ [$HT $HD $HF $HK $Hkc $Hfc]
  · ipureintro
    exact hne
  iintro ⟨HT, HD, HK⟩
  imod Sig.terminate_finally 0 ⊤ v1 kr 0 returnN $$ HT HA HK Hkr Hfr with ⟨-, Hdone⟩
  imodintro
  isplitl
  · iexact Hdone
  ipureintro
  rfl

end Main

/-! ## Adequacy -/

/-- The signature of the client: the ghost variable of the hand-off's inbox, over obligations,
goes in `ExtRes`. -/
abbrev clientSig : Sig := heapSig (ExtRes := GenMap (GhostVarR OblId))

/-- Over any flag at the client's signature, in every fair behavior from the initial
configuration, the commitments' guarantee holds. -/
theorem gMain_of_isBehavior {flagTr tokenTr : Loc → TrProp (EventCfg Exp State Empty)}
    (F : FlagSpec clientSig flagTr tokenTr) (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    gMain flagTr 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := clientSig) (main_pre F)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-- In every fair behavior from the initial configuration, the main thread returns `1`, a flag is
made that is always `0` until `1`, or `1`, and a hand-off cell is made that from then on always
holds `NONE` or a task. -/
theorem adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ rHandoff τ :=
  gMain_external_subset 0 τ (gMain_of_isBehavior Flag.spec τ hbeh hfair hpos hinit)

/-- Safety: in every fair behavior from the initial configuration, no thread is ever stuck, and
once the main thread has returned, its value is `1`. -/
theorem safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v1) τ :=
  (Sig.plwp_adequacy_temporal_safety_main (S := clientSig) (fun v => v = v1) (main_pre Flag.spec)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩).2

/-- Liveness and safety together, on the same fair behaviors. -/
theorem liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    (rMain 0 τ ∧ rHandoff τ) ∧ safetyIris 0 (fun _ v => v = v1) τ :=
  ⟨adequacy τ hbeh hfair hpos hinit, safety_adequacy τ hbeh hfair hpos hinit⟩

end Lantana.HeapLang.Examples.HandoffClient

end
