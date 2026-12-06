/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach

/-! Tests for the toy machine's language: concrete steps of each kind of thread, the harts'
code as it unfolds, the shape of the pool and the crashed threads before and after a cut, the
moves of the declared assumptions at a load, a store and the device's loop head, and the axioms
of the main lemmas. -/

namespace LantanaTest.ToyMach

open Lantana Lantana.ToyMach
open Iris.ProgramLogic (toVal Language PrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## States and pools -/

/-- The state at the start: the machine reset, generation `0`, the power off. -/
def offState : State := ⟨MState.reset, 0, false⟩

/-- The state after the first power-on. -/
def onState : State := ⟨MState.reset, 0, true⟩

/-- The state after the first cut. -/
def cutState : State := ⟨MState.reset, 1, false⟩

/-- The pool after the first power-on. -/
def pool : ThreadPool Expr := .power :: powerFork 0

/-! ## Concrete steps -/

/-- The power-on from the start forks the threads of generation `0`. -/
theorem primStep_powerOn :
    primStep (Expr.power, offState) [.powerOn] (Expr.power, onState, powerFork 0) :=
  (primStep_power_iff_of_pow_eq_false rfl).2 ⟨rfl, rfl, rfl, rfl⟩

/-- The cut advances the generation. -/
theorem primStep_cut : primStep (Expr.power, onState) [.powerOff] (Expr.power, cutState, []) :=
  (primStep_power_iff_of_pow_eq_true rfl).2 ⟨rfl, rfl, rfl, rfl⟩

/-- The primary's first step jumps to its first byte. -/
example : primStep (Expr.hart 0 .primary primaryProg, onState) []
    (.hart 0 .primary (code .send1), onState, []) :=
  (primStep_hart_iff_of_live ⟨rfl, rfl⟩).2
    ⟨rfl, rfl, _, _, HartStep.jump_iff.2 ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Its second step sends `1` to the device, and leaves the jump to the next byte. -/
example : primStep (Expr.hart 0 .primary (code .send1), onState) []
    (.hart 0 .primary (.jump .send2), ⟨⟨[0], fun _ => 0, none, [1]⟩, 0, true⟩, []) :=
  (primStep_hart_iff_of_live ⟨rfl, rfl⟩).2
    ⟨rfl, rfl, _, _, HartStep.send_iff.2 ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The state where the secondary holds the reservation. -/
def resvState : State := ⟨⟨[0], fun _ => 0, some .secondary, []⟩, 0, true⟩

/-- A store while the other hart holds the reservation retries in place. -/
theorem primStep_storeBlocked :
    primStep (Expr.hart 0 .primary (.store 1 .halt), resvState) []
      (.hart 0 .primary (.store 1 .halt), resvState, []) :=
  (primStep_hart_iff_of_live (by decide)).2
    ⟨rfl, rfl, _, _, HartStep.store_iff.2 (.inr ⟨by decide, rfl, rfl⟩), rfl, rfl⟩

/-- An unblocked store appends to the stores and moves the hart's view to it. -/
example : primStep (Expr.hart 0 .primary (.store 1 .halt), onState) []
    (.hart 0 .primary .halt,
      ⟨⟨[0, 1], fun h => if h = .primary then 1 else 0, none, []⟩, 0, true⟩, []) :=
  (primStep_hart_iff_of_live (by decide)).2
    ⟨rfl, rfl, _, _, HartStep.store_iff.2 (.inl ⟨by decide, rfl, rfl⟩), rfl, rfl⟩

/-- At its loop head the device may take its pop arm. -/
example : primStep (Expr.dev 0 .top, onState) [] (.dev 0 .pop, onState, []) :=
  (primStep_dev_iff_of_live (by decide)).2
    ⟨rfl, _, _, DevStep.top_iff.2 ⟨rfl, rfl, .inr rfl⟩, rfl, rfl⟩

/-- The pop arm emits the head of the queue. -/
example : primStep (Expr.dev 0 .pop, ⟨⟨[0], fun _ => 0, none, [1, 2]⟩, 0, true⟩) [.byteOut 1]
    (.dev 0 .top, ⟨⟨[0], fun _ => 0, none, [2]⟩, 0, true⟩, []) :=
  (primStep_dev_iff_of_live ⟨rfl, rfl⟩).2
    ⟨rfl, _, _, DevStep.pop_iff.2 ⟨rfl, .inl ⟨1, [2], rfl, rfl, rfl⟩⟩, rfl, rfl⟩

/-- After the cut, a hart of generation `0` loops in place. -/
example : primStep (Expr.hart 0 .primary primaryProg, cutState) []
    (.hart 0 .primary primaryProg, cutState, []) :=
  (primStep_hart_iff_of_not_live (by decide)).2 ⟨rfl, rfl, rfl, rfl⟩

/-- A hart's step emits nothing and forks nothing. -/
example {σ σ' : State} {es : List Event} {e' : Expr} {efs : List Expr}
    (hs : primStep (Expr.hart 0 .secondary secondaryProg, σ) es (e', σ', efs)) :
    es = [] ∧ efs = [] :=
  ⟨(primStep_hart_inv hs).1, (primStep_hart_inv hs).2.1⟩

/-- Every thread can step from the start. -/
example (e : Expr) : PrimStep.Reducible (e, offState) :=
  reducible_of_viewOk MState.viewOk_reset e

/-! ## The harts' code -/

/-- Each label holds one instruction and the jump to the next label. -/
example : code .spin = .reserve (.jump .spinLoad) := rfl

example : code .spinLoad = .load fun v => .jump (if v = 1 then .spinExit else .spinAgain) := rfl

example : code .spinAgain = .release (.jump .spin) := rfl

example : code .storeFlag = .store 1 (.jump .stop) := rfl

/-- The secondary's jump enters its loop. -/
example (μ : MState) : HartStep .secondary secondaryProg μ (code .spin) μ :=
  HartStep.jump_iff.2 ⟨rfl, rfl⟩

/-- The loop's first instruction takes the reservation. -/
example (μ : MState) :
    HartStep .secondary (code .spin) μ (.jump .spinLoad) { μ with resv := some .secondary } :=
  HartStep.reserve_iff.2 ⟨rfl, rfl⟩

/-- A load that reads `1` leads to the exit of the loop. -/
example :
    HartStep .secondary (code .spinLoad)
      ⟨[0, 1], fun _ => 0, some .secondary, []⟩ (.jump .spinExit)
      ⟨[0, 1], fun h => if h = .secondary then 1 else 0, some .secondary, []⟩ :=
  HartStep.load_iff.2 ⟨1, 1, Nat.zero_le _, rfl, rfl, rfl⟩

/-- A load that reads `0` leads back to the head of the loop. -/
example :
    HartStep .secondary (code .spinLoad)
      ⟨[0, 1], fun _ => 0, some .secondary, []⟩ (.jump .spinAgain)
      ⟨[0, 1], fun _ => 0, some .secondary, []⟩ :=
  HartStep.load_iff.2 ⟨0, 0, Nat.le_refl _, rfl, rfl, by
    congr
    funext h
    cases h <;> rfl⟩

/-- The step of an instruction lands below it, and the step of a jump, a boundary, does not. -/
example : (code .spin).Below (.jump .spin) → False := Prog.not_below_jump

example : Prog.Below (.jump .spinLoad) (code .spin) := .reserve _

/-- The device's choice of its pop arm lands below its loop head, and its pop does not. -/
example : DevProg.Below .pop .top ∧ ¬ DevProg.Below .top .pop := ⟨.pop, nofun⟩

/-! ## The shape of the pool and the crashed threads -/

/-- The pool after the first power-on has its shape. -/
theorem shape_pool : Shape pool onState :=
  Shape.step (i := 0) (Shape.init MState.reset) rfl primStep_powerOn

/-- After the first power-on, only the power thread is crashed. -/
theorem crashed_pool_iff (j : ThreadId) : Cfg.Crashed (pool, onState) j ↔ j = 0 := by
  rcases j with _ | _ | _ | _ | j
  · decide
  · decide
  · decide
  · decide
  · simp only [Cfg.Crashed]
    refine iff_of_false (fun ⟨_, he, _⟩ => ?_) (Nat.succ_ne_zero _)
    simp [pool, powerFork] at he

/-- After the cut, every thread of the pool is crashed. -/
example (j : ThreadId) : Cfg.Crashed (pool, cutState) j ↔ j < 4 :=
  crashed_iff_of_pow_eq_false rfl

/-- The cut crashes the threads at positions `1` to `3`. -/
example : (fun j => ¬ Cfg.Crashed (pool, onState) j ∧
      Cfg.Crashed (pool.set 0 .power ++ [], cutState) j) =
    fun j => 1 ≤ j ∧ j < 4 :=
  Shape.crashed_cut_eq (i := 0) rfl rfl primStep_cut shape_pool

/-- The power-on keeps the statuses. -/
example : Cfg.Crashed ([Expr.power].set 0 .power ++ powerFork 0, onState) =
    Cfg.Crashed ([Expr.power], offState) :=
  Shape.crashed_powerOn_eq (i := 0) rfl rfl primStep_powerOn (Shape.init MState.reset)

/-! ## The moves of the declared assumptions -/

/-- The secondary's load in its loop. -/
def loadProg : Prog := code .spinLoad

/-- A pool where the secondary, at position `2`, is at its load. -/
def loadPool : ThreadPool Expr :=
  [.power, .hart 0 .primary .halt, .hart 0 .secondary loadProg, .dev 0 .top]

/-- Two stores, the views at the first, the secondary holding the reservation. -/
def loadState : State := ⟨⟨[0, 1], fun _ => 0, some .secondary, []⟩, 0, true⟩

/-- The state after the secondary's load of store `1`. -/
def loadedState : State :=
  ⟨⟨[0, 1], fun h => if h = .secondary then 1 else 0, some .secondary, []⟩, 0, true⟩

/-- The secondary's load reads store `1`. -/
theorem primStep_load :
    primStep (Expr.hart 0 .secondary loadProg, loadState) []
      (.hart 0 .secondary (.jump .spinExit), loadedState, []) :=
  (primStep_hart_iff_of_live (by decide)).2
    ⟨rfl, rfl, _, _, HartStep.load_iff.2 ⟨1, 1, Nat.zero_le _, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- At that load, both stores become visible to the secondary, and a store beyond the stores is
not attempted. -/
example :
    Fairness.Assumptions.move (Idx := Idx) (loadPool, loadState)
      (loadPool.set 2 (.hart 0 .secondary (.jump .spinExit)) ++ [], loadedState)
      (.visible 2 0) = .reset ∧
    Fairness.Assumptions.move (Idx := Idx) (loadPool, loadState)
      (loadPool.set 2 (.hart 0 .secondary (.jump .spinExit)) ++ [], loadedState)
      (.visible 2 1) = .reset ∧
    Fairness.Assumptions.move (Idx := Idx) (loadPool, loadState)
      (loadPool.set 2 (.hart 0 .secondary (.jump .spinExit)) ++ [], loadedState)
      (.visible 2 5) = .stay := by
  have hm := loadMoves_move (tp := loadPool) (i := 2) rfl (by decide) primStep_load
  exact ⟨hm.visible_eq_reset 0 (by decide) (by decide),
    hm.visible_eq_reset 1 (by decide) (by decide), hm.visible_eq_stay 5 (by decide)⟩

/-- A pool where the primary, at position `1`, is at its store. -/
def storePool : ThreadPool Expr := [.power, .hart 0 .primary (.store 1 .halt)]

/-- A store blocked by the secondary's reservation is a refused attempt of the primary's
progress. -/
example : Fairness.Assumptions.move (Idx := Idx) (storePool, resvState)
      (storePool.set 1 (.hart 0 .primary (.store 1 .halt)) ++ [], resvState)
      (.progress 1) = .drop :=
  (storeMoves_move (tp := storePool) (i := 1) rfl (by decide) primStep_storeBlocked
    ).progress_eq_drop (by decide)

/-- A pool where the device, at position `1`, is at its loop head. -/
def devPool : ThreadPool Expr := [.power, .dev 0 .top]

/-- An idle step of the device at its loop head is a refused attempt of its arm. -/
example : Fairness.Assumptions.move (Idx := Idx) (devPool, onState)
      (devPool.set 1 (.dev 0 .top) ++ [], onState) (.arm 1) = .drop :=
  (topMoves_move (tp := devPool) (i := 1) rfl (by decide)
    ((primStep_dev_iff_of_live (by decide)).2
      ⟨rfl, _, _, DevStep.top_iff.2 ⟨rfl, rfl, .inl rfl⟩, rfl, rfl⟩)).arm_eq_drop nofun

/-- A step of the power thread grants nothing. -/
example : Fairness.Assumptions.Ungranted (Idx := Idx) (pool, onState)
    (pool.set 0 .power ++ [], cutState) :=
  ungranted_power rfl _ _ _

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.Prog.wellFounded_below' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Prog.wellFounded_below

/--
info: 'Lantana.ToyMach.Prog.below_or_of_hartStep' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prog.below_or_of_hartStep

/--
info: 'Lantana.ToyMach.DevProg.below_or_of_devStep' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms DevProg.below_or_of_devStep

/--
info: 'Lantana.ToyMach.primStep_hart_iff_of_live' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms primStep_hart_iff_of_live

/--
info: 'Lantana.ToyMach.reducible_of_viewOk' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms reducible_of_viewOk

/--
info: 'Lantana.ToyMach.viewOk_of_primStep' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms viewOk_of_primStep

/--
info: 'Lantana.ToyMach.Shape.step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shape.step

/--
info: 'Lantana.ToyMach.Shape.traceStep' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shape.traceStep

/--
info: 'Lantana.ToyMach.Shape.getElem?_current' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shape.getElem?_current

/--
info: 'Lantana.ToyMach.keepsCrashed_hart' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms keepsCrashed_hart

/--
info: 'Lantana.ToyMach.keepsCrashed_dev' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms keepsCrashed_dev

/--
info: 'Lantana.ToyMach.crashed_cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms crashed_cut_iff

/--
info: 'Lantana.ToyMach.Shape.crashed_cut_eq' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shape.crashed_cut_eq

/--
info: 'Lantana.ToyMach.Shape.crashed_powerOn_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shape.crashed_powerOn_eq

/--
info: 'Lantana.ToyMach.instOwnedActions' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instOwnedActions

/--
info: 'Lantana.ToyMach.loadMoves_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loadMoves_move

/--
info: 'Lantana.ToyMach.storeMoves_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms storeMoves_move

/--
info: 'Lantana.ToyMach.topMoves_move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms topMoves_move

/--
info: 'Lantana.ToyMach.ungranted_of_crashed' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ungranted_of_crashed

/--
info: 'Lantana.ToyMach.hold_of_strongFair' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hold_of_strongFair

end LantanaTest.ToyMach
