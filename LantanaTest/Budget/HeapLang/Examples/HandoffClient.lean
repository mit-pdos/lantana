/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.HandoffClient

/-! # Tests of the client of the hand-off, paid by units

The specification of `Lantana.HeapLang.Examples.HandoffClient.Budgeted` is stated over any flag:
it holds of the flag and of the stable flag, from their specifications paid by units, at the
layer `2` of the funds of `main`. The closed theorems depend on the standard axioms only. -/

namespace LantanaTest.Budget.HeapLang.Examples.HandoffClient
open Iris Iris.BI NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.HandoffClient
open Lantana.HeapLang.Examples.HandoffClient.Budgeted
open scoped Lantana.HeapLang.Sig

variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- `main` over the flag, paid by units at the layer `2`. -/
example (i : ThreadId) (kr kc : OblId) :
    l{{ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} 2 mainDepth ∗ thKids i {kr, kc} ∗
        ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗
        finallyI (Rank.succ (Flag.spec (S := S)).level) flagN kc 1 (flagAndHandoff Flag.spec) }}
      hl(v(&main) #()) @ S.known ; i ; ⊤
    l{{ RET Flag.v1; thCarriers i {kr} ∗ thKids i {kr} }} :=
  main_spec Flag.spec Flag.Budgeted.spec 2 (by layer_lt) i kr kc

/-- `main` over the stable flag, paid by units at the layer `2`. -/
example (i : ThreadId) (kr kc : OblId) :
    l{{ thCarriers i {kr, kc} ∗ Budget.unit {kr, kc} 2 mainDepth ∗ thKids i {kr, kc} ∗
        ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗
        finallyI (Rank.succ (FlagStable.spec (S := S)).level) flagN kc 1
          (flagAndHandoff FlagStable.spec) }}
      hl(v(&main) #()) @ S.known ; i ; ⊤
    l{{ RET Flag.v1; thCarriers i {kr} ∗ thKids i {kr} }} :=
  main_spec FlagStable.spec FlagStable.Budgeted.spec 2 (by layer_lt) i kr kc

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.Budgeted.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.adequacy

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.Budgeted.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.HandoffClient.Budgeted.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budgeted.liveness_safety

end LantanaTest.Budget.HeapLang.Examples.HandoffClient
