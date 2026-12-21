/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagFork

/-! # Tests of the flag set by a forked thread

The closed theorems of `Lantana.HeapLang.Examples.FlagFork` depend on the standard axioms
only. -/

namespace LantanaTest.HeapLang.Examples.FlagFork
open Lantana.HeapLang.Examples.FlagFork

/--
info: 'Lantana.HeapLang.Examples.FlagFork.main_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagFork.main_safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagFork.main_liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms main_liveness_safety

end LantanaTest.HeapLang.Examples.FlagFork
