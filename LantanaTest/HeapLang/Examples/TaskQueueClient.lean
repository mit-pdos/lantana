/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.TaskQueueClient

/-! # Tests of the client of the task queue

The programs and the initial configuration of `Lantana.HeapLang.Examples.TaskQueueClient`, and the
closed theorems, which depend on the standard axioms only. -/

namespace LantanaTest.HeapLang.Examples.TaskQueueClient
open Lantana Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.TaskQueueClient

/-- The reentrant task puts itself back at `n - 1` while `n > 0`, then sets the flag. -/
example : decrReentrant = hl_val(rec f a :=
    let q := fst(fst(a));
    let x := snd(fst(a));
    let n := snd(a);
    if n ≤ #0 then v(&Flag.set) x else v(&TaskQueue.putTask) q f ((q, x), n - #1)) := rfl

/-- `main` makes a task queue and a flag, runs the reentrant task at a chosen `n` and waits for
the flag. -/
example : main = hl_val(λ _,
    let q := v(&TaskQueue.init) #();
    let x := v(&Flag.init) #();
    let n := chooseNat();
    v(&decrReentrant) ((q, x), n);
    let r := v(&Flag.wait) x;
    r) := rfl

/-- The initial pool holds the main thread, the initial heap is empty. -/
example : tp0 = [hl(v(&main) #())] ∧ σ0 = ⟨∅⟩ := ⟨rfl, rfl⟩

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.gMain_of_isBehavior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gMain_of_isBehavior

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.HeapLang.Examples.TaskQueueClient
