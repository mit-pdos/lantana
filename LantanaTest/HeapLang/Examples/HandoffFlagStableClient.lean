/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.HandoffFlagStableClient

/-! # Tests of the client of the hand-off over the stable flag

The program of `Lantana.HeapLang.Examples.HandoffFlagStableClient` is the one of the client of the
hand-off, and the closed theorems depend on the standard axioms only. -/

namespace LantanaTest.HeapLang.Examples.HandoffFlagStableClient
open Lantana Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.HandoffFlagStableClient

/-- The initial pool is the hand-off client's: its main thread. -/
example : Examples.HandoffClient.tp0 = [hl(v(&Examples.HandoffClient.main) #())] := rfl

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.handoffClient_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms handoffClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.handoffClient_flag_stays' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms handoffClient_flag_stays

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.handoffClient_safety_adequacy' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms handoffClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.HandoffFlagStableClient.handoffClient_liveness_safety' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms handoffClient_liveness_safety

end LantanaTest.HeapLang.Examples.HandoffFlagStableClient
