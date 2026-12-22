/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagClient

/-! # Tests of the client of the flag

The programs and the initial configuration of `Lantana.HeapLang.Examples.FlagClient`, and the
closed theorems, which depend on the standard axioms only. -/

namespace LantanaTest.HeapLang.Examples.FlagClient
open Lantana Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.FlagClient

/-- The writer sets the flag at `xLoc` and returns the result. -/
example : writer = hl_val(λ _, let v := v(&Flag.set) #xLoc; v) := rfl

/-- The reader waits for the flag at `xLoc` and returns the result. -/
example : reader = hl_val(λ _, let v := v(&Flag.wait) #xLoc; v) := rfl

/-- The initial pool holds the writer and the reader, the initial heap `xLoc ↦ 0`. -/
example : tp0 = [hl(v(&writer) #()), hl(v(&reader) #())] ∧
    σ0 = ⟨Iris.Std.insert (M := HeapF) ∅ xLoc (some hl_val(#0))⟩ :=
  ⟨rfl, rfl⟩

/--
info: 'Lantana.HeapLang.Examples.FlagClient.gClient_of_isBehavior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gClient_of_isBehavior

/--
info: 'Lantana.HeapLang.Examples.FlagClient.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagClient.safety_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_of

/--
info: 'Lantana.HeapLang.Examples.FlagClient.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagClient.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.HeapLang.Examples.FlagClient
