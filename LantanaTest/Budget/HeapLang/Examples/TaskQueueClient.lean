/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.TaskQueueClient

/-! # Tests of the client of the task queue, paid by units

The runs of the reentrant task and the specification of `main` of
`Lantana.HeapLang.Examples.TaskQueueClient.Budgeted` are stated over any flag: they hold of the
flag and of the stable flag, from their specifications paid by units, `main` at the layer
`ℓf.succ` of its funds. The closed theorems depend on the standard axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.TaskQueueClient
open Iris Iris.BI NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Queue (QueueName)
open Lantana.HeapLang.TicketLock (TicketInfo IntMap)
open Lantana.HeapLang.Examples.TaskQueueClient
open Lantana.HeapLang.Examples.TaskQueueClient.Budgeted
open scoped Lantana.HeapLang.Sig

variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap (GhostVarR (List (Val × OblIds)))) S.Base]
  [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The runs of the task over the stable flag, paid by units of `decrDepth` at the layer `1`. -/
example (ql : Val) (γ : QueueName) (x : Loc) (k : OblId) (n : Int) :
    decrRes (FlagStable.spec (S := S)) ql γ x k n ⊢
      Task.Budgeted.knownRuns S.known 1 decrDepth decrReentrant (vArg ql x n) {k} :=
  decrReentrant_spec FlagStable.spec FlagStable.Budgeted.spec ql γ x k n

/-- `main` over the flag, paid by units at the layer `ℓf.succ`. -/
example (i : ThreadId) (kr kc : OblId) (hi : ∀ f : S.Idx, (FairChoices.choice f).thread ≠ i) :
    l{{ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} ℓf.succ mainDepth ∗ thKids i {kr, kc} ∗
        ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗
        finallyI (flagAndQueueLevel (Flag.spec (S := S))) flagN kc 1 (flagAndQueue Flag.spec) }}
      hl(v(&main) #()) @ S.known ; i ; ⊤
    l{{ RET Flag.v1; thCarriers i {kr} ∗ thKids i {kr} }} :=
  main_spec Flag.spec Flag.Budgeted.spec ℓf.succ (by layer_lt) i kr kc hi

/-- `main` over the stable flag, paid by units at the layer `ℓf.succ`. -/
example (i : ThreadId) (kr kc : OblId) (hi : ∀ f : S.Idx, (FairChoices.choice f).thread ≠ i) :
    l{{ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} ℓf.succ mainDepth ∗ thKids i {kr, kc} ∗
        ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗
        finallyI (flagAndQueueLevel (FlagStable.spec (S := S))) flagN kc 1
          (flagAndQueue FlagStable.spec) }}
      hl(v(&main) #()) @ S.known ; i ; ⊤
    l{{ RET Flag.v1; thCarriers i {kr} ∗ thKids i {kr} }} :=
  main_spec FlagStable.spec FlagStable.Budgeted.spec ℓf.succ (by layer_lt) i kr kc hi

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.Budgeted.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.adequacy

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.Budgeted.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.TaskQueueClient.Budgeted.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.liveness_safety

end LantanaTest.Budget.HeapLang.Examples.TaskQueueClient
