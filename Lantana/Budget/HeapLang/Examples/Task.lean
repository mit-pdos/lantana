/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Task
public import Lantana.Budget.HeapLang.ProofMode

/-! # Classes of tasks, with units

The triple and the contract of `Lantana.HeapLang.Examples.Task` for tasks of a depth `d`:
`taskAt Lt d` asks a unit of the depth `d` at the layer `Lt` for each obligation of the thread's
bill, and the contract `TaskContract r Perm d` (the resource fits at `r`, the triple holds from
the permission `Perm J`) names no measure. The class is `Task.TaskClass` of the contract, and a
task of a class with its resource is `Task.isTaskOf`. See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Task.Budgeted

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open Lantana.HeapLang.Examples.Task (TaskPred TaskClass)
open scoped Lantana.Measure Ordinals.Ordinal

section Contract
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The triple of a task `f a` of the depth `d` that discharges `K`: with the node and the bill
`G` of its thread, a unit of the depth `d` at the layer `Lt` for each of `G` and the resource
`P`, it gives the node and the bill back. -/
def taskAt (Lt : Layer) (d : Depth) (P : IProp GF) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    l{{{ threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
          Budget.unit G Lt d ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗ P }}}
        hl(v(&f) v(&a)) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K' \ K) }}})

instance taskAt_persistent (Lt : Layer) (d : Depth) (P : IProp GF) (f a : Val) (K : OblIds) :
    Persistent (taskAt Lt d P f a K) := by
  unfold taskAt; infer_instance

/-- The contract of the tasks of the depth `d` of a class `J`, relative to the permission
`Perm J`: the resource fits at `r`, and the triple holds from the permission. -/
def TaskContract (r : GF.I) (Perm : TaskPred GF Layer → IProp GF) (d : Depth)
    (J : TaskPred GF Layer) (Lt : Layer) (P : IProp GF) (f a : Val) (K : OblIds) : Prop :=
  Fits r P ∧ (⊢ Perm J -∗ taskAt Lt d P f a K)

/-- The contract is monotone in the class if the permission is antitone. -/
theorem taskContract_mono {r : GF.I} {Perm : TaskPred GF Layer → IProp GF} {d : Depth}
    (hPerm : ∀ J J', TaskPred.Subset J J' → Perm J' ⊢ Perm J) :
    TaskPred.Mono (TaskContract r Perm d) := by
  intro J J' hJJ' Lt P f a K ⟨hP, h⟩
  refine ⟨hP, ?_⟩
  iintro HP
  iapply h
  iapply hPerm J J' hJJ'
  iexact HP

/-- A task whose triple is valid with no permission is in the class, for every permission. -/
theorem taskClass_of_closed {r : GF.I} (Perm : TaskPred GF Layer → IProp GF) {d : Depth}
    {Lt : Layer} {P : IProp GF} {f a : Val} {K : OblIds} (hP : Fits r P)
    (h : ⊢ taskAt Lt d P f a K) : TaskClass (TaskContract r Perm d) Lt P f a K := by
  refine ⟨fun Lt' P' f' a' K' => Lt' = Lt ∧ P' = P ∧ f' = f ∧ a' = a ∧ K' = K, ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hP, ?_⟩
  iintro -
  iapply h

end Contract

end Lantana.HeapLang.Examples.Task.Budgeted
