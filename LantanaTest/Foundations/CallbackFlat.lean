/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Callback
public import Lantana.BaseLogic.Flat
public import Lantana.HeapLang.Examples.Cameras
public import Lantana.Trace.Adequacy.Safety

/-! # The reentrant callback at the flat model

The callback of `LantanaTest/Foundations/Callback.lean` at the flat model of the logic
(`Lantana/BaseLogic/Flat.lean`), which has no rank, over the cameras `exG Empty` of the examples
(`Lantana/HeapLang/Examples/Cameras.lean`): the labels are the cells at their instances (`Lab`),
read by the decoder at a knowledge as their content (`flatDec`). The decoder at what is known is
fixed before adequacy allocates the ghost names, and the program runs at it. The closed theorem
(`safety`, by `lwp_adequacy_safety`): in every fair behavior from the program alone, no thread is
ever stuck, and the program, once it has returned, has returned `()`. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.CallbackFlat

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang Lantana.HeapLang.Examples NoStepIndex
  NoStepIndex.Flat
open LantanaTest.Foundations.Callback

/-- The instances of the program logic over the cameras of the examples. -/
abbrev FInst : Type _ := Inst Empty Ordinals.Ordinal.{1} (exG Empty)

/-- The labels: the cells, at their instances. -/
abbrev Lab : Type _ := FInst × Loc

/-- The propositions: the flat world over the cameras of the examples, with the cells as
labels. -/
abbrev FProp : Type _ := FlatProp (GRes (exG Empty)) Lab

/-- The decoder at a knowledge reads a label as its cell. -/
abbrev flatDec (G : Call Empty Ordinals.Ordinal.{1} (exG Empty) → FProp) : DecGS FProp Lab :=
  ⟨fun c => cell c.1 G c.2⟩

/-- The empty heap. -/
abbrev σ0 : State := ⟨∅⟩

/-- **Safety of the callback.** In every fair behavior from the program alone, no thread is ever
stuck, and the main thread, once it has returned, has returned `()`. -/
theorem safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    safetyIris 0 (fun _ v => v = .lit .unit) τ := by
  letI : DecGS FProp Lab := flatDec (known flatDec .NotStuck)
  refine lwp_adequacy_safety (PROP := FProp) (Lv := Ordinals.Ordinal.{1}) σ0 [main k] 0 _ τ
    hbeh hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by simp) ?_
  intro _ _
  imod heapState_init (PROP := FProp) σ0 [main k] with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS Ordinals.Ordinal.{1} (exG Empty) := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ v => iprop(⌜v = .lit .unit⌝))
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 [main k] $$ HG
  rw [show List.range [main k].length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ [HT HB]
  · iapply main_lwp flatDec Prod.mk (fun _ _ _ => rfl) (nroot.@"cell") k 0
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

end LantanaTest.Foundations.CallbackFlat
