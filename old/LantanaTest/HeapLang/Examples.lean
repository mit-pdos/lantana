/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.World
public import Lantana.HeapLang.Examples.FlagFork

/-! # Tests of the examples of HeapLang

The programs of the examples and the closed world of the examples at `Empty` and at `Unit`.
The ticket locks, the queues and two clients have their own files in this directory.
See `Lantana/HeapLang/Examples/`. -/

namespace LantanaTest.HeapLang.Examples

open Lantana Lantana.HeapLang Lantana.HeapLang.Examples
open scoped Lantana.TrProp

/-! ## The programs -/

/-- `main` of the paper (§2) forks the setter of the flag it waits for. -/
example : FlagFork.main = hl_val(λ _,
    let x := v(&Flag.init) #();
    fork(v(&Flag.set) x);
    v(&Flag.wait) x;
    #42) := rfl

/-! ## The closed world -/

/-- The closed world of the examples has the ghost state of the temporal layer and of HeapLang
before allocation, and the cameras of the handoff. -/
noncomputable example : TemporalGpreS Empty Exp State Empty ExGF := inferInstance
noncomputable example : HeapStateGpreS ExGF := inferInstance

/-- The world of the examples at the index type `Unit`, the coin's. -/
noncomputable example : TemporalGpreS Unit Exp State Empty (ExFairGF Unit) := inferInstance
noncomputable example : HeapStateGpreS (ExFairGF Unit) := inferInstance

end LantanaTest.HeapLang.Examples
