/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagFork
public import Lantana.Budget.HeapLang.Examples.Flag

/-! # A flag set by a forked thread, with units

The main thread of `Lantana.HeapLang.Examples.FlagFork` against the specifications of
`Flag.Budgeted`.  Its funds are at a layer `L` above the flag's layer `ℓ`, so it waits for the
flag.  While it carries the flag's obligation, that obligation has its own gas at the layer `0`
(`Budget.gas_part`), where the fork takes the unit of the new thread (`Budget.unit_fork`).
`mainRes` and `main_pre` name no measure.
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.FlagFork.Budgeted

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Flag (flagTk isFlag v1)
open scoped Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-- The depth of `main`, which calls `Flag.init` and `Flag.wait` and forks `Flag.set`. -/
abbrev mainDepth : Depth :=
  Depth.above [Flag.Budgeted.initDepth, Flag.Budgeted.setDepth, Flag.Budgeted.waitDepth]

section Spec
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx] [FullDomain GF]

/-- The main thread, with funds of the layer `L` and the flag at a lower layer `ℓ`.  Besides
returning, it commits to creating a flag. -/
theorem main_spec (ℓ L : Layer) (h₀ : 0 < ℓ) (h : ℓ < L) (i : ThreadId) (kr kc : OblId) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&main) #()) ∗ thActive i ∗ thKids i {kr, kc} ∗
          thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} L mainDepth ∗ ⌜kr ≠ kc⌝ ∗
          oblKids kr ∅ ∗ oblKids kc ∅ ∗ finallyI returnN kr 1 (exits v42 @ i) ∗
          finallyI flagN kc 1 iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) }}}
        hl(v(&main) #()) @ i
      l{{{ (r : Val), RET r; threadExpr i [] hl(&r) ∗ ⌜r = v42⌝ ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) r }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HB, %hne, Hkr, Hkc, HFr, HFc⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold main
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.init) #()) HT
  gas_unit HB : Flag.Budgeted.initDepth
  iapply Flag.Budgeted.init_thread_spec L i {kr, kc} ℓ _ $$ [HT HK HG HB]
  · iframe
  iintro %x %k ⟨HT, %hk, HK, HG, Hkk, Hf, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  imod finallyI_discharge (E := ⊤) (.thread i) (({kr, kc} : OblIds).insert k)
    (fun _ _ => CoPset.mem_full) (by simp) $$ HK Hkc HFc [] with ⟨-, HK, #Dc⟩
  · iexists x, k, ℓ
    iexact Hflag
  imod Th.carriers_erase_discharged ⊤ i _ kc $$ HG Dc with HG
  have hkc : ∀ z, z ∈ (({kr, kc} : OblIds).insert k).erase kc ↔ z ∈ ({kr} : OblIds).insert k := by
    intro z
    simp at hk ⊢
    grind
  ihave HG := Th.carriers_congr hkc $$ HG
  ihave HK := Par.kids_congr hkc $$ HK
  ihave HGas := Budget.gas_subset _ _ (B := {kr}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HGas
  imod Budget.gas_part (L' := 0) h₀ k $$ Hf HGas with ⟨HGas, HGk⟩
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(fork(v(&Flag.set) #x)) HT
  have hsub : ({k} : OblIds) ⊆ ({kr} : OblIds).insert k := fun z hz => by
    rw [Iris.Std.LawfulSet.mem_singleton] at hz
    subst hz
    exact Std.ExtTreeSet.mem_insert_self
  gas_unit HU at 0
  imod Budget.unit_fork hsub (d' := Flag.Budgeted.setDepth) (by depth_lt) $$ HU with
    ⟨HF, Hmv, HUk⟩
  iapply lwp_fork (G := ({kr} : OblIds).insert k) (R := ∅) {k}
    iprop(oblKids k ∅ ∗ Budget.unit {k} 0 Flag.Budgeted.setDepth ∗ flagTk x k)
    hl(v(&Flag.set) #x) hsub $$ [] [HT HK HG HF Hmv Hkk HUk Htk]
  · iintro %j %Φ' !> ⟨HTj, HAj, HKj, HGj, Hkk, HUk, Htk⟩ HΦ'
    iapply lwp_mupd
    iapply Flag.Budgeted.set_thread_spec 0 j x {k} k ℓ [] $$ [HTj HKj HGj Hkk Htk HUk]
    · iframe HTj HKj HGj Hkk Htk HUk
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
  · iframe HT HK Hkk HUk Htk Hmv
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨HG, -⟩, HK⟩
  have hdiff : ∀ z, z ∈ ({kr} : OblIds).insert k \ {k} ↔ z ∈ ({kr} : OblIds) := by
    intro z
    simp at hk ⊢
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  gas_step
  gas_step
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #x) HT
  gas_unit HW : Flag.Budgeted.waitDepth
  iapply Flag.Budgeted.wait_spec L i x {kr} k ℓ h _ $$ [HT HG HW]
  · iframe
    iexact Hflag
  iintro ⟨HT, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  gas_step
  gas_step
  lwp_expr_simp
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

/-- The layer of the obligations of the main thread, whose funds are of the layer `2`. -/
abbrev mainLayer : Layer := 3

/-- The commitments of the main thread `i` and its resources. -/
def mainRes (i : ThreadId) : IProp GF :=
  iprop(∃ kr kc : OblId, finallyI returnN kr 1 (exits v42 @ i) ∗
    finallyI flagN kc 1 iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag x k ℓ) ∗
    (thKids i {kr, kc} ∗ thCarriers i {kr, kc} ∗ oblKids kr ∅ ∗ oblKids kc ∅ ∗ ⌜kr ≠ kc⌝ ∗
      Budget.seed {kr, kc} mainLayer))

instance mainRes_hasRank (i : ThreadId) :
    HasRank (mainRes (GF := GF) i) (Rank.succ (Rank.succ (Rank.succ Rank.zero))) := by
  unfold mainRes; exact HasRank.of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.le_succ _)))

/-- From the main thread's token, its running handle, its empty set of children and its empty
bill: its commitments, and its `lWP` from them. -/
theorem main_pre (i : ThreadId) :
    threadExpr (GF := GF) i [] hl(v(&main) #()) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m mainRes i ∗
        (mainRes i -∗ |={⊤}=>m lWP hl(v(&main) #()) @ i; ⊤ {{ lwp.liftTerm i mainPost }}) := by
  iintro HT HA HG HB
  imod untilI_alloc (E := ⊤) (.thread i) ∅ ∅ mainLayer 1 $$ [] HG HB with
    ⟨%kr, -, HG, HB, Hkr, Fkr, -, Akr⟩
  · iapply Par.le_thread
  imod Akr $$ %⊤ %returnN %iprop(True) %(exits v42 @ i) %_ %_ %_ %inferInstance %inferInstance
    %inferInstance %inferInstance [] with Ur
  · ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread i) _ _ mainLayer 1 $$ [] HG HB with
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
    iapply (Budget.seed_pair hne _).mpr
    iframe
  iintro HP
  unfold mainRes
  icases HP with ⟨%kr, %kc, HFr, HFc, HG, HB, Hkr, Hkc, %hne, HF⟩
  imod Budget.seed_unit (L := 2) (by layer_lt) mainDepth $$ HF with HF
  imodintro
  iapply main_spec 1 2 (by layer_lt) (by layer_lt) i kr kc $$ [HT HA HG HB HF Hkr Hkc HFr HFc]
  · iframe
    ipureintro
    exact hne
  iintro %r ⟨-, %hr, Hd⟩
  unfold lwp.liftTerm
  icases Hd with ⟨Hd, -⟩
  iframe Hd
  ipureintro
  exact hr

end Spec

/-! ## The guarantee -/

section Guarantee
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

-- With `RankLe.max_left`, `GuarOf` enumerates the guarantees of every part of `mainRes`.
attribute [-instance] NoStepIndex.RankLe.max_left in
theorem guar_mainRes (i : ThreadId) : ⊢@{IProp GF} mainRes i ⊨ₜ gMain i := by
  unfold mainRes gMain
  exact (intoGuar_exists_ghost (hP := mainRes_hasRank i)
    (hr := ⟨Rank.le_of_eq (Rank.max_of_lt (Rank.lt_succ_iff.mpr (Rank.le_succ _)))⟩) _ _).into_guar

end Guarantee

/-! ## Adequacy -/

section Adequacy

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
  imod main_pre 0 $$ HT HA HG HB with ⟨HP, Hwp⟩
  imodintro
  iexists _, ⟨mainRes 0, HasRank.fits⟩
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
  imod main_pre 0 $$ HT HA HG HB with ⟨HP, Hwp⟩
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

end Lantana.HeapLang.Examples.FlagFork.Budgeted
