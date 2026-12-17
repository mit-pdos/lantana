/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Examples.Task
public import Lantana.HeapLang.Examples.TaskClaims

/-! # Stored tasks as known claims, with units

The claims of `Lantana.HeapLang.Examples.TaskClaims` for tasks of a depth `d`: a run asks a unit
of the depth `d` at the layer `Lt` for each obligation of the thread's bill (`claims`), and a task
at a layer below `ℓ` is stored as its runs known at a rank `r` (`knownRuns`, `isKnownTask`). See
`docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Task.Budgeted

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.Measure Ordinals.Ordinal

/-- The run of the task `f a` of the depth `d` that discharges `K` with a unit of `d` at the layer
`Lt`, by a thread of the bill `bill`, from the parent `parent` of the task's obligations with the
children `kids`, in the context `ctx`. -/
structure UnitRun where
  Lt : Layer
  d : Depth
  f : Val
  a : Val
  K : OblIds
  bill : OblIds
  parent : Parent
  kids : OblIds
  ctx : List ECtxItem

section Known
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The claims of the runs of tasks with units, at the decoder of the world and at `⊤`: a run has
the precondition and the postcondition of `taskAt`. -/
def claims : lwp.Claims Exp Val (IProp GF) GF.Labels UnitRun where
  dec _ := inferInstance
  mask _ := ⊤
  expr c := hl(v(&c.f) v(&c.a))
  pre _ c i := iprop(threadExpr i c.ctx hl(v(&c.f) v(&c.a)) ∗ thKids i c.bill ∗
    thCarriers i c.bill ∗ Budget.unit c.bill c.Lt c.d ∗ Par.kids c.parent c.kids ∗ ⌜c.K ⊆ c.kids⌝)
  post _ c i rv := iprop(threadExpr i c.ctx hl(v(&rv)) ∗ thKids i c.bill ∗ thCarriers i c.bill ∗
    Par.kids c.parent (c.kids \ c.K))

/-- The runs of the task `f a` of the depth `d` that discharges `K` with a unit at the layer
`Lt`, as claims known at the rank `r`. -/
def knownRuns (r : GF.I) (Lt : Layer) (d : Depth) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∀ (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    claims.knownAt r .NotStuck ∅ ⟨Lt, d, f, a, K, G, p, K', C⟩)

instance knownRuns_hasRank (r : GF.I) (Lt : Layer) (d : Depth) (f a : Val) (K : OblIds) :
    HasRank (knownRuns r Lt d f a K) r := by
  unfold knownRuns; infer_instance

/-- A task `f a` of the depth `d` below the layer `ℓ` whose runs are known at the rank `r`: its
units are at a layer `Lt < ℓ`. -/
def isKnownTask (r : GF.I) (ℓ : Layer) (d : Depth) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ Lt : Layer, ⌜Lt < ℓ⌝ ∗ knownRuns r Lt d f a K)

instance isKnownTask_hasRank (r : GF.I) (ℓ : Layer) (d : Depth) (f a : Val) (K : OblIds) :
    HasRank (isKnownTask r ℓ d f a K) r := by
  unfold isKnownTask; infer_instance

variable {r : GF.I} {Lt : Layer} {d : Depth} {f a : Val} {K : OblIds}

theorem knownRuns_intro {P : IProp GF} (hP : Fits r P) (h : P ⊢ taskAt lwpFamily Lt d f a K) :
    P ⊢ knownRuns r Lt d f a K :=
  forall_intro fun G => forall_intro fun p => forall_intro fun K' => forall_intro fun C =>
    lwp.Claims.knownAt_intro hP fun _ _ => lwp.Claims.valid_of_lwp fun i =>
      (sep_mono_left <| h.trans <| (forall_elim i).trans <| (forall_elim G).trans <|
        (forall_elim p).trans <| (forall_elim K').trans <| forall_elim C).trans wand_elim_left

theorem knownRuns_taskAt : knownRuns r Lt d f a K ⊢ taskAt lwpFamily Lt d f a K :=
  forall_intro fun i => forall_intro fun G => forall_intro fun p => forall_intro fun K' =>
    forall_intro fun C => wand_intro <| (sep_mono_left <| (forall_elim G).trans <|
      (forall_elim p).trans <| (forall_elim K').trans <| forall_elim C).trans <|
        (lwp.Claims.knownAt_consistent (A := claims) (b := r)).client
          ⟨Lt, d, f, a, K, G, p, K', C⟩ i

theorem isKnownTask_intro {ℓ : Layer} {P : IProp GF} (hlt : Lt < ℓ) (hP : Fits r P)
    (h : P ⊢ taskAt lwpFamily Lt d f a K) : P ⊢ isKnownTask r ℓ d f a K :=
  (knownRuns_intro hP h).trans <| emp_sep.2.trans <| (sep_mono_left (pure_intro hlt)).trans <|
    exists_intro (Ψ := fun Lt => iprop(⌜Lt < ℓ⌝ ∗ knownRuns r Lt d f a K)) Lt

end Known

end Lantana.HeapLang.Examples.Task.Budgeted
