/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import LantanaTest.Cameras

/-! Tests for adequacy: the two adequacy theorems and the single-step simulation depend only on
the standard axioms; the two theorems at the closed world of the test cameras, for an abstract
language, with their instances found; a closed use whose resource is an invariant at the rank
`1`, allocated at the top level of the premise. -/

namespace LantanaTest.Adequacy

open Iris Iris.BI Iris.ProofMode Lantana Lantana.Model
open Iris.ProgramLogic (Language EvContext)
open LantanaTest.Cameras
open scoped Lantana.TrProp

/-- info: 'Lantana.run_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_step

/--
info: 'Lantana.lwp_adequacy_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Lantana.World.lwp_adequacy_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lwp_adequacy_safety

/--
info: 'Lantana.lwp_adequacy_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lwp_adequacy_temporal

section Closed

variable {Idx Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- The world signature of the test cameras. -/
local notation "W" => modelSig Idx Expr State Event

noncomputable instance : TemporalGpreS Idx Expr State Event (W).I (W).G := {}

variable (σ : State) (tp : ThreadPool Expr) (τ : Trace (EventCfg Expr State Event))
  (hbeh : isBehavior τ) (hfair : fairScheduling τ)
  (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)

/-- The temporal theorem at the closed world: the interpretation is found; the theorem allocates
the ghost state of the temporal layer. -/
example (hinit : (τ.seq 0).cfg = (tp, σ)) (G R : TrProp (EventCfg Expr State Event))
    (hGR : G ⊆ R) :=
  lwp_adequacy_temporal (Ectx := Ectx) (GF := W) σ tp G R hGR τ hbeh hfair hhold hpos hinit

/-- The safety theorem at the closed world. -/
example (hinit : (τ.seq 0).cfg = (tp, σ)) (j : ThreadId) (Φ : ThreadId → Val → Prop)
    (hj : j < tp.length) :=
  lwp_adequacy_safety (Ectx := Ectx) (PROP := IProp W) σ tp j Φ τ hbeh hfair hhold hpos hinit hj

/-- A closed use: the empty pool, an invariant allocated at the top level of the premise as the
resource at the rank `1`, which guarantees `True`. -/
example (N : Namespace) (hinit : (τ.seq 0).cfg = ([], σ)) :
    (⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) τ := by
  refine lwp_adequacy_temporal (Ectx := Ectx) (Val := Val) (GF := W) σ [] ⌜True⌝ₜ ⌜True⌝ₜ
    (fun _ h => h) τ hbeh hfair hhold hpos hinit ?_
  intro _ _
  iintro
  imod inv_alloc N ⊤ iprop(True) $$ [] with #HI
  · itrivial
  imodintro
  letI SI : StateInterp Expr State Event (IProp W) := ⟨fun _ _ _ => iprop(True)⟩
  letI : LantanaGS Expr State Event Val (W).I (IProp W) :=
    { toTemporalGS := inferInstance, toStateInterp := SI, forkPost := fun _ _ => iprop(True) }
  iexists SI, fun _ _ => iprop(True), fun _ _ => iprop(True)
  isplitr
  · simp only [SI, stateInterp]
    itrivial
  iintro - -
  imodintro
  iexists 1, ⟨inv N iprop(True), HasRank.fits⟩
  isplitr
  · iapply guar_true
  isplitr
  · iexact HI
  iintro -
  imodintro
  iapply BigSepL.bigSepL_nil.mpr
  iempintro

end Closed

end LantanaTest.Adequacy
