/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.Coin

/-! Tests of the coin (`Lantana.HeapLang.Examples.Coin`): the end-to-end statement, the world at the
index type `Unit`, and the axioms of the rule of a fair choice, of the specification of
`waitZero` and of the end-to-end statement. -/

namespace LantanaTest.HeapLang.ExamplesCoin

open Lantana Lantana.HeapLang Lantana.HeapLang.Examples

/-- On every behavior from the initial configuration on which the threads are fairly scheduled
and the coin is strongly fair, the flag is `0` until it is `1`, and then `1`, the writer returns
`()` and the reader returns `1`. -/
example (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hcoin : Coin.coin.strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (Coin.tp0, FlagClient.σ0)) :
    FlagClient.rClient τ :=
  Coin.adequacy τ hbeh hfair hcoin hpos hinit

/-- The world of the examples at the index type `Unit`. -/
noncomputable example : TemporalGpreS Unit Exp State Empty (ExFairGF Unit).I (ExFairGF Unit).G :=
    inferInstance
noncomputable example : HeapStateGpreS (ExFairGF Unit).G := inferInstance

/-! The rule of a fair choice, the specification of `waitZero` and the end-to-end statement
depend only on the standard axioms. -/

/--
info: 'Lantana.HeapLang.lwp_chooseNat_fair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_chooseNat_fair

/--
info: 'Lantana.HeapLang.Examples.Coin.waitZero_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coin.waitZero_spec

/--
info: 'Lantana.HeapLang.Examples.Coin.adequacy' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coin.adequacy

end LantanaTest.HeapLang.ExamplesCoin
