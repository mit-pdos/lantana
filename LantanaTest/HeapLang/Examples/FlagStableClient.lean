/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.FlagStableClient

/-! # Tests of the client of the stable flag

The program of `Lantana.HeapLang.Examples.FlagStableClient` is the one of the client of the flag,
and the closed theorems depend on the standard axioms only. -/

namespace LantanaTest.HeapLang.Examples.FlagStableClient
open Lantana Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.FlagStableClient

/-- The initial pool is the client's: the writer and the reader of the flag. -/
example : Examples.FlagClient.tp0 =
    [hl(v(&Examples.FlagClient.writer) #()), hl(v(&Examples.FlagClient.reader) #())] :=
  rfl

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.flagClient_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.flagClient_flag_stays' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_flag_stays

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.flagClient_safety_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_safety_of

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.flagClient_safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.FlagStableClient.flagClient_liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flagClient_liveness_safety

end LantanaTest.HeapLang.Examples.FlagStableClient
