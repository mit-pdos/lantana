/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Task
public import Lantana.Budget.HeapLang.ProofMode
public import Lantana.Budget.Core.Ranks

/-! # Stored tasks, with units

The stored tasks of `Lantana.HeapLang.Examples.Task` for tasks of a depth `d`:
`taskAt X Lt d f a K` asks a unit of the depth `d` at the layer `Lt` for each obligation of the
thread's bill, where the plain file asks fuel at a measure. A task at a layer below `ℓ` is stored
as claims known at the rank `r` (`isKnownTask r ℓ d f a K`, for the hand-off) or as the floor at
`r` of `taskAt` (`isTask r X ℓ d f a K`, for the task queue).
See `docs/budget.md`, §8. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Task.Budgeted

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

section Stored
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The judgment of a task `f a` of the depth `d` that discharges `K`, in the family `X`: with the
node and the bill `G` of its thread and a unit of the depth `d` at the layer `Lt` for each of `G`,
`f a` runs at `⊤` and gives the node and the bill back. -/
def taskAt (X : lwp.Hyp Exp Val GF) (Lt : Layer) (d : Depth) (f a : Val) (K : OblIds) :
    IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
        Budget.unit G Lt d ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ -∗
      X (i, ⊤, hl(v(&f) v(&a)), fun rv => iprop(threadExpr i C hl(v(&rv)) ∗ thKids i G ∗
        thCarriers i G ∗ Par.kids p (K' \ K))))

omit [InvGS GF] [FairChoices Idx] in
theorem taskAt_mono {X Y : lwp.Hyp Exp Val GF} (h : X ≤ Y) (Lt : Layer) (d : Depth)
    (f a : Val) (K : OblIds) : taskAt X Lt d f a K ⊢ taskAt Y Lt d f a K :=
  forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => wand_mono_right (Lattice.pi_le_iff_entails.1 h _)

/-- A task `f a` of the depth `d` below the layer `ℓ`: its units are at a layer `Lt < ℓ`, and it
is stored as the floor at `r` of its judgment in `X`. -/
def isTask (r : GF.I) (X : lwp.Hyp Exp Val GF) (ℓ : Layer) (d : Depth) (f a : Val)
    (K : OblIds) : IProp GF :=
  iprop(∃ Lt : Layer, ⌜Lt < ℓ⌝ ∗ floor r (taskAt X Lt d f a K))

instance isTask_hasRank (r : GF.I) (X : lwp.Hyp Exp Val GF) (ℓ : Layer) (d : Depth) (f a : Val)
    (K : OblIds) : HasRank (isTask r X ℓ d f a K) r := by
  unfold isTask; infer_instance

omit [InvGS GF] [FairChoices Idx] in
theorem isTask_mono (r : GF.I) {X Y : lwp.Hyp Exp Val GF} (h : X ≤ Y) (ℓ : Layer) (d : Depth)
    (f a : Val) (K : OblIds) : isTask r X ℓ d f a K ⊢ isTask r Y ℓ d f a K :=
  exists_mono fun _ => sep_mono_right <| floor_mono (taskAt_mono h _ d f a K)

end Stored

/-! ## Stored tasks as known claims -/

/-- The run of the task `f a` of the depth `d` that discharges `K` with a unit of `d` at the layer
`Lt`, by a thread of the bill `bill`, from the parent `parent` of the task's obligations with the
children `kids`, in the context `ctx`. -/
structure Run where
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
def claims : lwp.Claims Exp Val (IProp GF) GF.Labels Run where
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
