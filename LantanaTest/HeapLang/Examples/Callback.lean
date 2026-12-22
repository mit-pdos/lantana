/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Callback

/-! # Tests of the callback that stores itself

The program `main` stores the task of its cell; a direct call of the task of a cell from the
cell's invariant, by `lwp_apply` of the known calls; the guarantee of the main thread's commitment
is the property of the runs; and the closed theorems of `Lantana.HeapLang.Examples.Callback`,
which depend on the standard axioms only. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Examples.Callback
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.Callback
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure

/-- Once the cell `c` holds `l`, the function that `main` stores in it is the task of `l`. -/
example (l : Loc) :
    hl_val(rec f n := if n ≤ #0 then #() else (xchg(#l, f)) (n - #1)) = task l := rfl

section Variable
variable {S : Sig}

/-- A call of the task of the cell `l` at `n`, from the cell's invariant: the known calls of the
task (`task_known`) apply as a triple. -/
example (i : ThreadId) (D : OblIds) (l : Loc) (n : Int) :
    l{{ inv taskN (taskCell l) ∗ thCarriers i D ∗ Obl.fuels D (cost n : Measure) }}
      hl(v(&(task l)) #n) @ S.known ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D }} := by
  lwp_start
  iintro ⟨#Hinv, HD, HF⟩ HΦ
  ihave Ht := task_known l n D $$ Hinv
  lwp_apply Ht $$ [$HD $HF] with %v ⟨HT, %hv, HD⟩
  subst hv
  iapply HΦ
  iframe HT HD

/-- The commitment to return `()`, a finally at level `0`, guarantees at level `1` that the thread
returns `()`. -/
example (G : S.Know) (i : ThreadId) (k : OblId) :
    TrProp.inferredAt S.bound (S.level.dec G) 1 (finallyI 0 returnN k 1 (exits hl_val(#()) @ i)) =
      returnsUnit i :=
  rfl

end Variable

/-- The specification of `main` at `heapSig`. -/
example (i : ThreadId) (D : OblIds) (k : Int) :
    l{{ thCarriers i D ∗ Obl.fuels D (mainCost k : Measure) }}
      (main k) @ heapSig.known ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i D }} :=
  main_spec (S := heapSig) i D k

/--
info: 'Lantana.HeapLang.Examples.Callback.safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety

/--
info: 'Lantana.HeapLang.Examples.Callback.liveness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness

/--
info: 'Lantana.HeapLang.Examples.Callback.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.HeapLang.Examples.Callback

end
