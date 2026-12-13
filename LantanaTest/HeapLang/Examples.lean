/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.Nondet
public import Lantana.HeapLang.Examples.FlagFork
public import Lantana.HeapLang.Examples.FlagStableClient
public import Lantana.HeapLang.Examples.HandoffClient
public import Lantana.HeapLang.Examples.HandoffFlagStableClient
public import Lantana.HeapLang.Examples.ExtendedInt

/-! Tests of the examples: the trace-level facts of the flags, the programs of `nondet`, of
FlagFork's `main` and of the handoff, the closed world of the adequacy corollaries, the `exits`
notation, the handoff's guarantee, the clients' corollaries, the extended integers
(`ExtendedInt`), and the axioms of the end-to-end corollaries. -/

namespace LantanaTest.HeapLang.Examples

open Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

variable {GF : WorldSig}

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

/-- `nondet` forks `nest` on the flag it creates and waits for it. -/
example : Nondet.nondet = hl_val(λ _,
    let n := chooseNat();
    let x := v(&Flag.init) #();
    fork(v(&Nondet.nest) x n);
    v(&Flag.wait) x) := rfl

/-- The closed world of the examples has the ghost state of the temporal layer and of HeapLang
before allocation, and the handoff's camera. -/
noncomputable example : TemporalGpreS Empty Exp State Empty ExGF.I ExGF.G := inferInstance
noncomputable example : HeapStateGpreS ExGF.G := inferInstance
noncomputable example : Handoff.HandoffG ExGF := inferInstance

/-- `exits v @ i` is the final expression of thread `i` (the notation parses identifiers). -/
example [HeapStateGS GF.G] (i : ThreadId) (v : Val) :
    (exits v @ i : IProp GF) = threadExpr i [] (.val v) := rfl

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

/-- The end-to-end statement of `FlagFork`, liveness and safety. -/
example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (FlagFork.tp0, FlagFork.σ0)) :
    FlagFork.rMain 0 τ ∧ safetyIris 0 (fun _ v => v = FlagFork.v42) τ :=
  FlagFork.main_liveness_safety τ hbeh hfair hpos hinit

/-- The handoff's guarantee: the cell always holds `NONE` or a task. -/
example (b : Loc) : (□ₜ Handoff.handoffInvTrSpec b) ⊆ Handoff.handoffTr b :=
  Handoff.handoffInvTrSpec_handoffTr b

/-- The clients of the stable flag export its stronger property: once the flag is `1`, it stays
`1`. -/
example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (FlagClient.tp0, FlagClient.σ0)) :
    FlagStable.flagStaysTr FlagClient.xLoc τ :=
  FlagStable.isFlagTr_stays _ τ (FlagStableClient.flagClient_adequacy τ hbeh hfair hpos hinit).1

example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (HandoffClient.tp0, HandoffClient.σ0)) :
    (◇ₜ (∃ₜ x : Loc, FlagStable.flagStaysTr x)) τ :=
  HandoffFlagStableClient.handoffClient_flag_stays τ hbeh hfair hpos hinit

section ExtendedInt
open ExtendedInt ExtendedInt.ExtInt
open scoped ExtendedInt

/-- The representations, the order, and its decision by cases. -/
example : intoVal ((3 : Int) : ExtInt) = hl_val((#1, #(3 : Int))) := rfl
example : intoVal -∞ = hl_val((#0, #())) ∧ intoVal +∞ = hl_val((#2, #())) := ⟨rfl, rfl⟩
example : LtRel -∞ ((-7 : Int) : ExtInt) ∧ ¬ LtRel +∞ +∞ := by decide
example : decide (LtRel ((2 : Int) : ExtInt) ((5 : Int) : ExtInt)) = true := rfl
example (x y : ExtInt) : decide (LtRel x y) = ltb x y := decide_ltRel x y

/-- `lt` compares the tags, then the integers. -/
example : ExtendedInt.lt = hl_val(λ a b,
    let ta := fst(a);
    let tb := fst(b);
    if ta < tb then #true
    else if tb < ta then #false
    else if ta = #1 then snd(a) < snd(b)
    else #false) := rfl

end ExtendedInt

/-! The end-to-end corollaries of the examples depend only on the standard axioms. -/

/--
info: 'Lantana.HeapLang.Examples.FlagFork.main_liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagFork.main_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.FlagClient.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagClient.liveness_safety

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HandoffClient.liveness_safety

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.flagClient_liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagStableClient.flagClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.handoffClient_liveness_safety' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HandoffFlagStableClient.handoffClient_liveness_safety

/--
info: 'Lantana.HeapLang.Examples.ExtendedInt.lwp_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExtendedInt.lwp_lt

end LantanaTest.HeapLang.Examples
