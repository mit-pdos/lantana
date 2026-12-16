/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Callback
public import Lantana.BaseLogic.Flat
public import Lantana.HeapLang.Examples.Cameras
public import Lantana.Trace.Adequacy.Safety
public import Lantana.Trace.Adequacy.Temporal

/-! # The reentrant callback at the flat model

The callback of `LantanaTest/Foundations/Callback.lean` at the flat model of the logic
(`Lantana/BaseLogic/Flat.lean`), which has no rank, over the cameras `exG Empty` of the examples
(`Lantana/HeapLang/Examples/Cameras.lean`): the labels are the cells and the obligations, read by
the decoder at a knowledge as the cell and as the content of the main thread's commitment to
return (`flatDec`). The closed theorems allocate the state's ghost names, then choose the decoder
at what is known, at which the program runs. In every fair behavior from the program alone:
the main thread returns `()` (`liveness`, by `lwp_adequacy_temporal_gen`); no thread is ever
stuck, and the program, once it has returned, has returned `()` (`safety`, by
`lwp_adequacy_safety_gen`); both at once (`liveness_safety`). -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.CallbackFlat

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang Lantana.HeapLang.Examples NoStepIndex
  NoStepIndex.Flat
open LantanaTest.Foundations.Callback
open scoped Lantana.TrProp

/-- The propositions: the flat world over the cameras of the examples, with the cells and the
obligations as labels. -/
abbrev FProp : Type _ := FlatProp (GRes (exG Empty)) (Loc ⊕ OblId)

/-- The decoder at a knowledge reads the label of a cell as the cell, and the label of an
obligation as the content of the main thread's commitment to return on it. -/
abbrev flatDec [ModelGS_gen Empty (exG Empty)] [HeapGS_gen Ordinals.Ordinal.{1} (exG Empty)]
    (G : Call → FProp) : DecGS FProp (Loc ⊕ OblId) :=
  ⟨fun | .inl l => cell G l | .inr o => returnContent 0 o⟩

/-- The empty heap. -/
abbrev σ0 : State := ⟨∅⟩

/-- **Safety of the callback.** In every fair behavior from the program alone, no thread is ever
stuck, and the main thread, once it has returned, has returned `()`. -/
theorem safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    safetyIris 0 (fun _ v => v = .lit .unit) τ := by
  refine lwp_adequacy_safety_gen (PROP := FProp) (Lv := Ordinals.Ordinal.{1}) (G := ⌜True⌝ₜ) σ0
    [main k] 0 _ τ hbeh hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit
    (by simp) (.ofEarlySI fun {_ _} => ?_)
  imod heapState_init (PROP := FProp) σ0 [main k] with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS_gen Ordinals.Ordinal.{1} (exG Empty) := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  letI : DecGS FProp (Loc ⊕ OblId) := flatDec ((tasks flatDec).known .NotStuck ∅)
  imodintro
  iexists inferInstance
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ v => iprop(⌜v = .lit .unit⌝))
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  iapply mupd_exists_guarAt_true
  ihave HG := init_threads σ0 [main k] $$ HG
  rw [show List.range [main k].length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ [HT HB]
  · iapply main_lwp flatDec Sum.inl (fun _ _ => rfl) (nroot.@"cell") k 0
    iframe
  iintro %v ⟨%hv, -, -⟩
  imod Th.terminate ⊤ 0 $$ HA HK with #Hd
  imodintro
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    exact hv

/--
info: 'LantanaTest.Foundations.CallbackFlat.safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety

/-- **Liveness of the callback.** In every fair behavior from the program alone, the main thread
returns `()`. -/
theorem liveness (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    returnsUnit 0 τ := by
  refine lwp_adequacy_temporal_gen (PROP := FProp) (Lv := Ordinals.Ordinal.{1}) σ0
    [main k] (returnsUnit 0) _ (fun _ h => h) τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (φ := fun _ => True)
    (.ofEarlySI fun {_ _} => ?_)
  imod heapState_init (PROP := FProp) σ0 [main k] with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS_gen Ordinals.Ordinal.{1} (exG Empty) := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  letI : DecGS FProp (Loc ⊕ OblId) := flatDec ((tasks flatDec).known .NotStuck ∅)
  haveI hret : ∀ o, Stored (returnContent (PROP := FProp) 0 o) (.inr o : Loc ⊕ OblId) :=
    fun _ => ⟨rfl⟩
  imodintro
  iexists inferInstance
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ v => iprop(⌜v = .lit .unit⌝))
  isplit
  · ipureintro
    trivial
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 [main k] $$ HG
  rw [show List.range [main k].length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_live flatDec Sum.inl (fun _ _ => rfl) (nroot.@"cell") k 0 Sum.inr hret
    $$ HT HA HK HB with ⟨%o, HP, Hwp⟩
  imodintro
  iexists Level.succ Level.zero, _
  iframe HP
  isplitr
  · iapply guarAt_returnRes 0 o (Level.lt_succ _)
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/--
info: 'LantanaTest.Foundations.CallbackFlat.liveness' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness

/-- **Liveness and safety of the callback**, over the same fair behaviors. -/
theorem liveness_safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    returnsUnit 0 τ ∧ safetyIris 0 (fun _ v => v = .lit .unit) τ :=
  ⟨liveness k τ hbeh hfair hpos hinit, safety k τ hbeh hfair hpos hinit⟩

/--
info: 'LantanaTest.Foundations.CallbackFlat.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.Foundations.CallbackFlat
