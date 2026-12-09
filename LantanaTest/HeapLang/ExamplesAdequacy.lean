/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.CertDischarge
public import Lantana.HeapLang.Examples.NonstrictMove
public import Lantana.HeapLang.Examples.Paradox

/-! Tests of the case studies that test the adequacy theorem: `CertDischarge` (the program, the
end-to-end corollaries and their axioms), `NonstrictMove` (the loop and its run, the refutation
of the non-strict move and its axioms) and `Paradox` (the world and the run of the two
loops). -/

namespace LantanaTest.HeapLang.ExamplesAdequacy

open Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

/-- `main` stores `1`, then `2`, into its first argument. -/
example : CertDischarge.main = hl_val(λ x y, x ← #1; x ← #2; #()) := rfl

/-- The initial heap of the end-to-end statement holds `0` at `x` and `7` at `y`. -/
example : CertDischarge.σ0.get? CertDischarge.x0 = some (some CertDischarge.v0) ∧
    CertDischarge.σ0.get? CertDischarge.y0 = some (some CertDischarge.v7) := by
  simp only [State.get?, Iris.Std.LawfulPartialMap.get?_insert]
  decide

/-- The end-to-end statement of `CertDischarge`, liveness and safety. -/
example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (CertDischarge.tp0, CertDischarge.σ0)) :
    CertDischarge.rMain CertDischarge.x0 CertDischarge.y0 τ ∧
      safetyIris 0 (fun _ v => v = hl_val(#())) τ :=
  CertDischarge.liveness_safety τ hbeh hfair hpos hinit

/-! The end-to-end corollaries depend only on the standard axioms. -/

/--
info: 'Lantana.HeapLang.Examples.CertDischarge.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertDischarge.liveness_safety

/-- The loop steps to itself. -/
example : NonstrictMove.loop = hl_val(rec loop _ := loop #()) := rfl

/-- The run of the loop stays in the initial configuration. -/
example (m : Nat) :
    (NonstrictMove.loopRun.seq m) = ((NonstrictMove.tp0, NonstrictMove.σ0), []) :=
  rfl

/-- The non-strict move is refuted (a hypothesis of the theorem, not an axiom). -/
example : ¬ ∀ [InvDomain ExGF] [ModelGS Empty ExGF] [HeapGS ExGF],
    NonstrictMove.OblMoveNonstrict ExGF :=
  NonstrictMove.absurd

/--
info: 'Lantana.HeapLang.Examples.NonstrictMove.absurd' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NonstrictMove.absurd

/-- The paradox's world has its counters and its ghost map of obligations. -/
noncomputable example : Paradox.ParadoxG ExGF := inferInstance

/-- Both loops take a trace step at every position of the fair run. -/
example (m : Nat) :
    TraceStep 0 (Paradox.loopRun.seq m).cfg [] (Paradox.loopRun.seq (m + 1)).cfg ∧
      TraceStep 1 (Paradox.loopRun.seq m).cfg [] (Paradox.loopRun.seq (m + 1)).cfg :=
  ⟨Paradox.loopRun_traceStep m (by decide), Paradox.loopRun_traceStep m (by decide)⟩

end LantanaTest.HeapLang.ExamplesAdequacy
