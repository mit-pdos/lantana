/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana
public import Lantana.HeapLang.Examples.Coin

/-! Tests of the coin (`Lantana.HeapLang.Examples.Coin`): the end-to-end statement and the world
at the index type `Unit`. -/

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
noncomputable example : TemporalGpreS Unit Exp State Empty (ExFairGF Unit) := inferInstance
noncomputable example : HeapStateGpreS (ExFairGF Unit) := inferInstance

end LantanaTest.HeapLang.ExamplesCoin
