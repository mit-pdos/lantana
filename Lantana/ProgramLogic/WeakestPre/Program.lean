/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.IProp
public import Lantana.Prelude.Ids
public import Lantana.ProgramLogic.Configuration

/-! # The parameters of a program

What the weakest precondition `lwp` of a language takes from the program besides its code: the
interpretation of the state, which sees the events so far and the thread pool, and the
postcondition of forked threads (`LProgramG`); and the configurations of which a weakest
precondition is a family (`LConf`): a thread, a mask, an expression and a postcondition.

## Main statements
`LProgramG`, `LConf` -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex

/-- The state interpretation and the postcondition of forked threads. -/
class LProgramG (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3) [∀ X, UCMRA (GF X)]
    (Expr State : Type) (Event Val : outParam Type) where
  /-- The interpretation of the state `σ` after the events `es` of the run so far, with the
  thread pool `tp`. -/
  stateInterp : State → List Event → ThreadPool Expr → iProp B GF
  /-- The postcondition of the forked thread `i` at the value `v` it returns. -/
  forkPost : ThreadId → Val → iProp B GF

export LProgramG (stateInterp forkPost)

/-- A configuration: a thread, a mask, an expression and a postcondition. The weakest
preconditions are families of configurations. -/
abbrev LConf (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3) [∀ X, UCMRA (GF X)]
    (Expr Val : Type) : Type 3 :=
  ThreadId × NSet Name × Expr × (Val → iProp B GF)

end Lantana

end
