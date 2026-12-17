/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.World
public import Lantana.HeapLang.Examples.Nondet
public import Lantana.HeapLang.Examples.FlagFork
public import Lantana.HeapLang.Examples.Coin
public import Lantana.HeapLang.Examples.ExtendedInt
public import Lantana.HeapLang.Examples.CertDischarge
public import Lantana.HeapLang.Examples.NonstrictMove
public import Lantana.HeapLang.Examples.Paradox
public import Lantana.HeapLang.Examples.HandoffClient

/-! # Tests of the examples of HeapLang

The trace facts of the two flags, the programs of the examples, the closed world of the examples
at `Empty` and at `Unit`, the runs of `NonstrictMove` and `Paradox`, and the extended integers.
The ticket locks, the queues, a client against the specification of `Flag.set` and a client of
the task queue have their own tests in `LantanaTest/HeapLang/Examples/`. -/

namespace LantanaTest.HeapLang.Examples

open Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

/-! ## The flags -/

/-- The run `0, 1, 0, 1, 1, …` separates the guarantees of the two flags. -/
example (l : Loc) : ∃ τ : Trace (EventCfg Exp State Empty),
    Flag.flagTrSpec l τ ∧ ¬ FlagStable.flagTrSpec l τ :=
  ⟨_, Flag.flagRun_satisfies_guarantee l, FlagStable.flagRun_violates_guarantee l⟩

/-- Both flags respond: a `0` is eventually followed by a `1`. -/
example (l : Loc) : FlagStable.flagTrSpec l ⊆ Flag.flagResponse l :=
  fun τ h m hm h₀ => TrProp.eventually_mono TrProp.always_elim _
    (FlagStable.flagTrSpec_flagResponse l τ h m hm h₀)

/-- The flag is `1` at the positions `1`, `3`, `4`, … of the run. -/
example (l : Loc) : Flag.pointsToTr l Flag.v1 ⟨3, Flag.flagRun l⟩ :=
  (Flag.flagRun_at l 3 _).mpr rfl

/-! ## The programs -/

/-- `nondet` forks `nest` on the flag it creates and waits for it. -/
example : Nondet.nondet = hl_val(λ _,
    let n := chooseNat();
    let x := v(&Flag.init) #();
    fork(v(&Nondet.nest) x n);
    v(&Flag.wait) x) := rfl

/-- `main` of the paper (§2) forks the setter of the flag it waits for. -/
example : FlagFork.main = hl_val(λ _,
    let x := v(&Flag.init) #();
    fork(v(&Flag.set) x);
    v(&Flag.wait) x;
    #42) := rfl

/-- The receiver runs the task it finds in the cell. -/
example : Handoff.receive =
    hl_val(rec loop b := match !b with | none() => loop b | some(x) => (fst(x)) (snd(x))) :=
  rfl

/-- `main` stores `1`, then `2`, into its first argument. -/
example : CertDischarge.main = hl_val(λ x y, x ← #1; x ← #2; #()) := rfl

/-- The initial heap of the end-to-end statement holds `0` at `x` and `7` at `y`. -/
example : CertDischarge.σ0.get? CertDischarge.x0 = some (some CertDischarge.v0) ∧
    CertDischarge.σ0.get? CertDischarge.y0 = some (some CertDischarge.v7) := by
  simp only [State.get?, Iris.Std.LawfulPartialMap.get?_insert]
  decide

/-- The loop steps to itself. -/
example : NonstrictMove.loop = hl_val(rec loop _ := loop #()) := rfl

/-! ## The closed world -/

/-- The closed world of the examples has the ghost state of the temporal layer and of HeapLang
before allocation, and the cameras of the handoff and of the paradox. -/
noncomputable example : TemporalGpreS Empty Exp State Empty ExGF := inferInstance
noncomputable example : HeapStateGpreS ExGF := inferInstance
noncomputable example : Handoff.HandoffG ExGF := inferInstance
noncomputable example : Paradox.ParadoxG ExGF := inferInstance

/-- The world of the examples at the index type `Unit`, the coin's. -/
noncomputable example : TemporalGpreS Unit Exp State Empty (ExFairGF Unit) := inferInstance
noncomputable example : HeapStateGpreS (ExFairGF Unit) := inferInstance

/-! ## The runs of the limits -/

/-- The run of the loop stays in the initial configuration. -/
example (m : Nat) :
    (NonstrictMove.loopRun.seq m) = ((NonstrictMove.tp0, NonstrictMove.σ0), []) :=
  rfl

/-- Both loops take a trace step at every position of the fair run. -/
example (m : Nat) :
    TraceStep 0 (Paradox.loopRun.seq m).cfg [] (Paradox.loopRun.seq (m + 1)).cfg ∧
      TraceStep 1 (Paradox.loopRun.seq m).cfg [] (Paradox.loopRun.seq (m + 1)).cfg :=
  ⟨Paradox.loopRun_traceStep m (by decide), Paradox.loopRun_traceStep m (by decide)⟩

/-! ## The extended integers -/

section ExtendedInt
open ExtendedInt ExtendedInt.ExtInt
open scoped ExtendedInt

/-- The representations, the order, and its decision by cases. -/
example : intoVal ((3 : Int) : ExtInt) = hl_val((#1, #(3 : Int))) := rfl
example : intoVal -∞ = hl_val((#0, #())) ∧ intoVal +∞ = hl_val((#2, #())) := ⟨rfl, rfl⟩
example : LtRel -∞ ((-7 : Int) : ExtInt) ∧ ¬ LtRel +∞ +∞ := by decide
example : decide (LtRel ((2 : Int) : ExtInt) ((5 : Int) : ExtInt)) = true := rfl

/-- `lt` compares the tags, then the integers. -/
example : ExtendedInt.lt = hl_val(λ a b,
    let ta := fst(a);
    let tb := fst(b);
    if ta < tb then #true
    else if tb < ta then #false
    else if ta = #1 then snd(a) < snd(b)
    else #false) := rfl

end ExtendedInt

end LantanaTest.HeapLang.Examples
