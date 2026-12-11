/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Flag
public import Lantana.HeapLang.Examples.World

/-! # A flag set by a forked thread

The program `main` of the paper (§2): the main thread creates a flag, forks a thread that sets it,
waits for it and returns `42`.

The main thread holds two obligations at layer `1`: `kr`, with the commitment
`finallyI returnN kr 1 (exits 42 @ i)` to return `42`, and `kc`, with the commitment to create a
flag. It creates the flag's obligation `k` at layer `0` below itself (`Flag.init_thread_spec`),
discharges `kc` at once with the flag, and moves `k` to the forked thread, which sets the flag
(`Flag.set_thread_spec`) and terminates. The main thread then waits with the fuel of `kr` at
layer `1` (the layer above the flag's, which is why `kr` is at layer `1`), and discharges `kr` with
its final value (`threadExpr_terminate_finally`). The measure is `10 + μ_init + μ_wait` for `kr`
and `kc`, and the flag's obligation gets `3 + (1 + μ_set)`: three steps of the main thread until
the fork, one unit for its move, and the forked thread.

`main_adequacy` is the end-to-end statement, from the adequacy theorem
`lwp_adequacy_temporal` in the closed world `ExGF`: HeapLang's ghost state is allocated with
`heapState_init`, the state interpretation is HeapLang's and forked threads have the
postcondition `True`. The guarantee `gMain` of the commitments `mainRes` is inferred
(`IntoGuar`, from the flag's instance `Flag.guarOf_isFlag`): the flag's location is
trace-visible (the target is a `TrProp.exists` over `Loc`), its obligation, its layer and the names
of the commitments are ghost.
`main_safety_adequacy` is the safety statement from `lwp_adequacy_safety`.

The end-to-end corollaries depend only on the standard axioms (checked in
`LantanaTest.HeapLang.Examples`).
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagFork

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag isFlagTr flagTrSpec v1)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The program -/

/-- `λ _, let x := init (); fork (set x); wait x; 42`. -/
def main : Val :=
  hl_val(λ _,
    let x := v(&Flag.init) #();
    fork(v(&Flag.set) x);
    v(&Flag.wait) x;
    #42)

/-- The value `42`. -/
def v42 : Val := hl_val(#42)

/-- The namespaces of the two commitments of the main thread: to return, to create a flag. -/
def returnN : Namespace := nroot.@"flag_fork_ret"
def flagN : Namespace := nroot.@"flag_fork_flag"

/-! ## The specification -/

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]
  [FullDomain GF]

/-- `main` returns `42` and keeps its commitment to create a flag. -/
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kr, kc} ∗
          thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 1 μ) ∗ ⌜kr ≠ kc⌝ ∗
          oblKids kr ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kr 1 (exits v42 @ i) ∗
          finallyI flagN kc 1 iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) }}}
        hl(v(&main) #()) @ i
      l{{{ (v : Val), RET v; threadExpr i [] hl(&v) ∗ ⌜v = v42⌝ ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) v }}} := by
  obtain ⟨μfi, hfi⟩ := Flag.init_thread_spec (GF := GF)
  obtain ⟨μfs, hfs⟩ := Flag.set_thread_spec (GF := GF)
  obtain ⟨μfw, hfw⟩ := Flag.wait_spec (GF := GF)
  refine ⟨10 + μfi + μfw, fun i kr kc => ?_⟩
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hkr, Hkc, HFr, HFc⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfw⟩
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfi⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold main
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μfi (Ordinals.Ordinal.zero_le _) $$ Hfi with Hfi
  -- The flag's obligation `k` pays the steps until the fork, its move to the forked thread,
  -- and the forked thread.
  iapply hfi i {kr, kc} 0 (((3 : Nat) : Measure) + (1 + μfs)) _ $$ [HT HK HG Hfi]
  · iframe
  iintro %x %k ⟨HT, %hk, HK, HG, Hkk, Hf, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  -- Keep the commitment: the flag exists.
  imod finallyI_discharge (E := ⊤) (.thread i) (({kr, kc} : OblIds).insert k)
    (fun _ _ => CoPset.mem_full) (by simp) $$ HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · iexists x, k, 0
    iexact Hflag
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ (({kr, kc} : OblIds).insert k).erase kc ↔ z ∈ ({kr} : OblIds).insert k := by
    intro z
    simp at hk ⊢
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HF := Obl.fuels_subset _ (B := {kr}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HF
  icases (Obl.fuel_add k _ _ _).mp $$ Hf with ⟨Hf, Hfr⟩
  icases (Obl.fuel_add k _ _ _).mp $$ Hfr with ⟨Hmv, Hfj⟩
  icases Obl.fuels_add 3 6 _ $$ HF with ⟨Hf₃, HF⟩
  ihave Hf₃ := Obl.fuels_insert _ k 0 _ $$ Hf Hf₃
  lwp_step HT HG Hf₃
  lwp_step HT HG Hf₃
  lwp_expr_simp
  lwp_bind hl(fork(v(&Flag.set) #x)) HT
  have hsub : ({k} : OblIds) ⊆ ({kr} : OblIds).insert k := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  iapply lwp_fork (G := ({kr} : OblIds).insert k) (R := ∅) {k}
    iprop(oblKids k ∅ ∗ Obl.fuel k 0 μfs ∗ flagTk x k)
    hl(v(&Flag.set) #x) hsub $$ [] [HT HK HG Hf₃ Hmv Hkk Hfj Htk]
  · -- The forked thread sets the flag and terminates.
    iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Hkk, Hfj, Htk⟩ HΦ'
    iapply lwp_mupd
    iapply hfs j x {k} k 0 [] $$ [HTj HKj HGj Hkk Htk Hfj]
    · iframe HTj HKj HGj Hkk Htk
      isplitl [Hfj]
      · iapply BigSepS.bigSepS_singleton.mpr
        iexact Hfj
      isplitl
      · ipureintro
        exact Iris.Std.LawfulSet.mem_singleton.mpr rfl
      · iexact Hflag
    iintro ⟨-, HKj, -, -⟩
    imod Th.terminate ⊤ j $$ HAj [HKj] with #Hdone
    · iapply Par.kids_congr _ $$ HKj
      intro z
      simp only [Std.ExtTreeSet.mem_erase, Iris.Std.LawfulSet.mem_singleton,
        Std.ExtTreeSet.not_mem_empty]
      grind
    imodintro
    iapply HΦ'
    unfold lwp.liftTerm
    isplitl
    · iexact Hdone
    · ipureintro
      trivial
  · iframe HT HK Hkk Hfj Htk
    isplitl [HG Hf₃]
    · iapply stepPre_nil $$ HG Hf₃
    · unfold Obl.fuels
      iapply BigSepS.bigSepS_singleton.mpr
      iexists _
      iexact Hmv
  iintro ⟨HT, ⟨HG, -⟩, HK⟩
  have hdiff : ∀ z, z ∈ ({kr} : OblIds).insert k \ {k} ↔ z ∈ ({kr} : OblIds) := by
    intro z
    simp at hk ⊢
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #x) HT
  ihave Hfw := BigSepS.bigSepS_subseteq (Y := ({kr} : OblIds))
    (fun z hz => by simp at hz ⊢; simp [hz]) $$ Hfw
  imod Obl.fuel_layer_mono_set {kr} (ℓ₁ := Ordinals.Ordinal.succ 0) μfw
    (Ordinals.Ordinal.le_of_eq Ordinals.Ordinal.one_eq_succ_zero.symm) $$ Hfw with Hfw
  iapply hfw i x {kr} k 0 _ $$ [HT HG Hfw]
  · iframe
    iexact Hflag
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  lwp_step HT HG HF
  lwp_step HT HG HF
  lwp_expr_simp
  -- The return value discharges the commitment to return, and the thread terminates.
  rw [show (hl(#42) : Exp) = .val v42 from rfl]
  iapply lwp_value_mupd'.mpr
  imod threadExpr_terminate_finally i ⊤ v42 kr returnN (fun _ _ => CoPset.mem_full)
    $$ HT HA HK Hkr HFr with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  isplitr
  · ipureintro
    rfl
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) (μ : Measure) : IProp GF :=
  iprop(∃ kr kc : OblId, finallyI returnN kr 1 (exits v42 @ i) ∗
    finallyI flagN kc 1 iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
    (thKids i {kr, kc} ∗ thCarriers i {kr, kc} ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ ⌜kr ≠ kc⌝ ∗
      [∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 1 μ))

instance mainRes_hasRank (i : ThreadId) (μ : Measure) :
    HasRank (mainRes (GF := GF) i μ) (Rank.succ (Rank.succ (Rank.succ Rank.zero))) := by
  unfold mainRes; exact HasRank.of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.le_succ _)))

/-- The postcondition of the main thread. -/
abbrev mainPost : ThreadId → Val → IProp GF := fun _ v => iprop(⌜v = v42⌝)

/-- From the main thread's token, its running handle, its empty set of children and its empty
bill: its commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) :
    threadExpr (GF := GF) i [] hl(v(&main) #()) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ μ : Measure, mainRes i μ ∗
        (mainRes i μ -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  obtain ⟨μ, hmain⟩ := main_spec (GF := GF)
  iintro HT HA HG HB
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ 1 μ $$ [] HG HB with
    ⟨%kr, -, HG, HB, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %returnN %iprop(True) %(exits v42 @ i) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with Ur
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ 1 μ $$ [] HG HB with
    ⟨%kc, %hkc, HG, HB, Hkc, Fkc, -, Akc⟩
  · iapply Par.le_thread
  imod Akc $$ %⊤ %flagN %iprop(True) %iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ)
    %_ %_ %_ %inferInstance %inferInstance %inferInstance %inferInstance [] with Uc
  · ipureintro
    trivial
  have hne : kr ≠ kc := by
    rintro rfl
    exact hkc Std.ExtTreeSet.mem_insert_self
  have hG : ∀ z, z ∈ ((∅ : OblIds).insert kr).insert kc ↔ z ∈ ({kr, kc} : OblIds) := by
    intro z
    simp
    grind
  imodintro
  iexists μ
  isplitl [Ur Uc HG HB Hkr Hkc Fkr Fkc]
  · unfold mainRes finallyI
    iexists kr, kc
    iframe Ur Uc Hkr Hkc
    isplitl [HG]
    · iapply Par.kids_congr hG $$ HG
    isplitl [HB]
    · iapply Th.carriers_congr hG $$ HB
    isplitr
    · ipureintro
      exact hne
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kr, %kc, HFr, HFc, HG, HB, Hkr, Hkc, %hne, HF⟩
  imodintro
  iapply hmain i kr kc $$ [HT HA HG HB HF Hkr Hkc HFr HFc]
  · iframe
    ipureintro
    exact hne
  iintro %v ⟨-, %hv, Hd⟩
  unfold lwp.liftTerm
  icases Hd with ⟨Hd, -⟩
  iframe Hd
  ipureintro
  exact hv

end Spec

/-! ## Traces and the guarantee -/

section Guarantee

/-- The main thread `i` returns `42`, and a flag gets created that is `0` until it is `1`, and
then `1`. -/
def rMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v42)) ∧ₜ ◇ₜ (∃ₜ x : Loc, isFlagTr x)

/-- What the commitments guarantee: eventually the main thread has exited with `42`, and
eventually a flag exists; the ghost names and the resources do not show. -/
def gMain (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  ◇ₜ TrProp.state (ThreadExprSat i [] (.val v42)) ∧ₜ ◇ₜ (∃ₜ x : Loc, flagTrSpec x) ∧ₜ
    ⌜True⌝ₜ

theorem gMain_external_subset (i : ThreadId) : gMain i ⊆ rMain i := by
  intro τ ⟨hr, ⟨m, hm, ⟨x, hx⟩, hb⟩, _⟩
  exact ⟨hr, m, hm, ⟨x, Flag.flagTrSpec_external_subset x _ hx⟩, hb⟩

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

-- With `RankLe.max_left`, `GuarOf` enumerates the guarantees of every part of `mainRes`.
attribute [-instance] NoStepIndex.RankLe.max_left in
theorem guar_mainRes (i : ThreadId) (μ : Measure) :
    ⊢@{IProp GF} mainRes i μ ⊨ₜ gMain i := by
  unfold mainRes gMain
  exact (intoGuar_exists_ghost (hP := mainRes_hasRank i μ)
    (hr := ⟨Rank.le_of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.le_succ _)))⟩) _ _).into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

/-- The initial pool: the main thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&main) #())]

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

/-- In every fair behavior from the initial configuration, the main thread returns `42`, and a
flag gets created that is `0` until it is `1`, and then `1`. -/
theorem main_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ := by
  refine lwp_adequacy_temporal (GF := ExGF) σ0 tp0 (gMain 0) (rMain 0)
    (gMain_external_subset 0) τ hbeh
    hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HG HB with ⟨%μ, HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes 0 μ, HasRank.fits⟩
  isplitr
  · iapply guar_mainRes
  iframe HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Safety: in every fair behavior from the initial configuration, no thread is ever
stuck, and once the main thread has returned, its value is `42`. -/
theorem main_safety_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    safetyIris 0 (fun _ v => v = v42) τ := by
  refine lwp_adequacy_safety (GF := ExGF) σ0 tp0 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by decide) ?_
  intro _ _ _ _
  imod heapState_init σ0 tp0 with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS ExGF := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), mainPost
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 tp0 $$ HG
  rw [show List.range (List.length tp0) = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HG, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_pre 0 $$ HT HA HG HB with ⟨%μ, HP, Hwp⟩
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/-- Liveness and safety together, over the same fair behaviors. -/
theorem main_liveness_safety (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ ∧ safetyIris 0 (fun _ v => v = v42) τ :=
  ⟨main_adequacy τ hbeh hfair hpos hinit, main_safety_adequacy τ hbeh hfair hpos hinit⟩

end Adequacy

end Lantana.HeapLang.Examples.FlagFork
