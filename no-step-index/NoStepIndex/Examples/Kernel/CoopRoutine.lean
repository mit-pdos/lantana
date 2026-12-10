import NoStepIndex.Examples.Kernel.Coop
import NoStepIndex.Examples.Kernel.SwtchRoutine

/-! # The cooperative kernel with the switch as a routine

The cooperative kernel of `Examples/Kernel/Coop.lean`, with its switch implemented by the routine
of `Examples/Kernel/SwtchRoutine.lean` instead of the `swtch` instruction. The program
`coopRoutineProg` holds the scheduler and `yield`, both calling the switch at `aRoutine = 44`,
`procA` and `procB` (unchanged: they call `yield` at `23`), and the routine at `44`; it has no
`swtch` instruction (`coopRoutineProg_not_isSwtch`). It is a program of the cooperative kernel
(`coopRoutineProg_code : CoopCode coopRoutineProg aRoutine`), whose switch point is the entry of
the routine (`coopRoutineProg_routine`). The initial state is the cooperative kernel's
(`coopInit`).

Nothing about the kernel is proved again here: the processes, the scheduler, the initialisation
and adequacy are proved once for every program of the cooperative kernel and every implemented
switch (`CoopCode.safe`), and the routine is an implementation (`routine_linked`).
`coopRoutine_safe`: from `coopInit`, however the two harts interleave, no thread of any reachable
configuration is stuck. -/

noncomputable section

namespace NoStepIndex.Kernel
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-- A program that contains the routine at `asw` has the entry of the routine at `asw`. -/
theorem RoutineAt.of_contains {P : Program} {asw : Nat} (h : Contains P (routineCode asw)) :
    RoutineAt P asw :=
  ⟨h.get (by simp [routineCode]), h.get (by simp [routineCode]), h.get (by simp [routineCode])⟩

/-- The address of the switch routine: after `procB`. -/
abbrev aRoutine : Nat := 44

/-- The code of the cooperative kernel on the routine: the scheduler and `yield`, calling the
switch at `aRoutine`, `procA`, `procB`, and the routine at `aRoutine`. -/
def coopRoutineCode : List (Nat × Instr) :=
  schedCode aRoutine ++ yieldCode aRoutine ++ procACode ++ procBCode ++ routineCode aRoutine

/-- The program of the cooperative kernel on the routine. Interrupts stay off. -/
def coopRoutineProg : Program where
  instr a := List.lookup a coopRoutineCode
  tvec := 0

/-- The program is one of the cooperative kernel, with the switch at `aRoutine`. -/
theorem coopRoutineProg_code : CoopCode coopRoutineProg aRoutine where
  sched := by unfold Contains; decide
  yield := by unfold Contains; decide
  procA := by unfold Contains; decide
  procB := by unfold Contains; decide

/-- The entry of the routine is at `aRoutine`. -/
theorem coopRoutineProg_routine : RoutineAt coopRoutineProg aRoutine :=
  RoutineAt.of_contains (by unfold Contains; decide)

/-- The program has no `swtch` instruction: no instruction of its code is one. -/
theorem coopRoutineProg_not_isSwtch (a : Nat) : ¬IsSwtch coopRoutineProg a := by
  have hall : ∀ x ∈ coopRoutineCode, x.2 ≠ .swtch := by decide
  show List.lookup a coopRoutineCode ≠ some .swtch
  generalize coopRoutineCode = l at hall ⊢
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.lookup]
    split
    · exact fun h => hall x List.mem_cons_self (Option.some.inj h)
    · exact ih fun y hy => hall y (List.mem_cons_of_mem x hy)

/-- **The cooperative kernel with the switch as a routine is safe.** From `coopInit`, however the
two harts interleave, no thread of any reachable configuration of `coopRoutineProg` is stuck. -/
theorem coopRoutine_safe (es' : List (MExpr coopRoutineProg)) (σ' : MState)
    (hsteps : ([.boot], coopInit) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') :=
  coopRoutineProg_code.safe coopRoutineProg_routine routine_linked es' σ' hsteps

end NoStepIndex.Kernel

end
