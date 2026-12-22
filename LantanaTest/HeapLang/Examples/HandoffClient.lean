/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.HandoffClient

/-! # Tests of the client of the hand-off

The program and the initial configuration of `Lantana.HeapLang.Examples.HandoffClient`, the task
`set x` of the flag at what is known, and the closed theorems, which depend on the standard axioms
only. -/

namespace LantanaTest.HeapLang.Examples.HandoffClient
open Iris Iris.BI NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.HandoffClient
open scoped Lantana.HeapLang.Sig

/-- `main` forks the receiver, sends it the task `set x` and waits for the flag `x`. -/
example : main = hl_val(λ _,
    let b := ref(none());
    fork(v(&Handoff.receive) b);
    let x := v(&Flag.init) #();
    v(&Handoff.send) b v(&Flag.set) x;
    let r := v(&Flag.wait) x;
    r) := rfl

/-- The initial pool holds the main thread, the initial heap is empty. -/
example : tp0 = [hl(v(&main) #())] ∧ σ0 = ⟨∅⟩ := ⟨rfl, rfl⟩

/-- The task `set x` of the stable flag, below the layer `1`, at the closing signature. -/
example (x : Loc) (k : OblId) :
    FlagStable.flagTk x k ∗ oblKids k ∅ ∗ FlagStable.isFlag x k 1 ⊢@{clientSig.iProp}
      Task.isTask clientSig.known 1 Flag.set hl_val(#x) {k} :=
  isTask_set FlagStable.spec x k 1 1 Ordinals.Ordinal.zero_lt_one

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.gMain_of_isBehavior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gMain_of_isBehavior

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.HeapLang.Examples.HandoffClient
