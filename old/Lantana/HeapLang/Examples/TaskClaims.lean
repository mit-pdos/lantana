/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Task
public import Lantana.ProgramLogic.Combined.Claims

/-! # Stored tasks as known claims

The normal form of a stored task: the runs of the task of `Lantana.HeapLang.Examples.Task` at the
plain judgment are claims (`claims`), at the decoder of the world and at `⊤`, with the
precondition and the postcondition of `taskAt`; a task is stored as its runs known at a rank `r`
(`knownRuns`, `isKnownTask`). They are known from a capture that fits at `r` and entails the
judgment of the task (`knownRuns_intro`), and they give the judgment back by the consistency of
what is known (`knownRuns_taskAt`). See `docs/consistent-knowledge.md`. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Task

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.Measure Ordinals.Ordinal

/-- The run of the task `f a` that discharges `K` with `μ` units of fuel at the layer `ℓt`, by a
thread of the bill `bill`, from the parent `parent` of the task's obligations with the children
`kids`, in the context `ctx`. -/
structure Run where
  ℓt : Layer
  μ : Measure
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

/-- The claims of the runs of tasks, at the decoder of the world and at `⊤`: a run has the
precondition and the postcondition of `taskAt`. -/
def claims : lwp.Claims Exp Val (IProp GF) GF.Labels Run where
  dec _ := inferInstance
  mask _ := ⊤
  expr c := hl(v(&c.f) v(&c.a))
  pre _ c i := iprop(threadExpr i c.ctx hl(v(&c.f) v(&c.a)) ∗ thKids i c.bill ∗
    thCarriers i c.bill ∗ ([∗set] g ∈ c.bill, Obl.fuel g c.ℓt c.μ) ∗ Par.kids c.parent c.kids ∗
    ⌜c.K ⊆ c.kids⌝)
  post _ c i rv := iprop(threadExpr i c.ctx hl(v(&rv)) ∗ thKids i c.bill ∗ thCarriers i c.bill ∗
    Par.kids c.parent (c.kids \ c.K))

/-- The runs of the task `f a` that discharges `K` with `μ` units of fuel at the layer `ℓt`, as
claims known at the rank `r`. -/
def knownRuns (r : GF.I) (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∀ (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    claims.knownAt r .NotStuck ∅ ⟨ℓt, μ, f, a, K, G, p, K', C⟩)

instance knownRuns_hasRank (r : GF.I) (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) :
    HasRank (knownRuns r ℓt μ f a K) r := by
  unfold knownRuns; infer_instance

/-- A task `f a` below the layer `ℓ` whose runs are known at the rank `r`: its fuel is at a layer
`ℓt < ℓ`. -/
def isKnownTask (r : GF.I) (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure, knownRuns r ℓt μ f a K)

instance isKnownTask_hasRank (r : GF.I) (ℓ : Layer) (f a : Val) (K : OblIds) :
    HasRank (isKnownTask r ℓ f a K) r := by
  unfold isKnownTask; infer_instance

variable {r : GF.I} {ℓt : Layer} {μ : Measure} {f a : Val} {K : OblIds}

theorem knownRuns_intro {P : IProp GF} (hP : Fits r P) (h : P ⊢ taskAt lwpFamily ℓt μ f a K) :
    P ⊢ knownRuns r ℓt μ f a K :=
  forall_intro fun G => forall_intro fun p => forall_intro fun K' => forall_intro fun C =>
    lwp.Claims.knownAt_intro hP fun _ _ => lwp.Claims.valid_of_lwp fun i =>
      (sep_mono_left <| h.trans <| (forall_elim i).trans <| (forall_elim G).trans <|
        (forall_elim p).trans <| (forall_elim K').trans <| forall_elim C).trans wand_elim_left

theorem knownRuns_taskAt : knownRuns r ℓt μ f a K ⊢ taskAt lwpFamily ℓt μ f a K :=
  forall_intro fun i => forall_intro fun G => forall_intro fun p => forall_intro fun K' =>
    forall_intro fun C => wand_intro <| (sep_mono_left <| (forall_elim G).trans <|
      (forall_elim p).trans <| (forall_elim K').trans <| forall_elim C).trans <|
        (lwp.Claims.knownAt_consistent (A := claims) (b := r)).client
          ⟨ℓt, μ, f, a, K, G, p, K', C⟩ i

theorem isKnownTask_intro {ℓ : Layer} {P : IProp GF} (hlt : ℓt < ℓ) (μ : Measure)
    (hP : Fits r P) (h : P ⊢ taskAt lwpFamily ℓt μ f a K) : P ⊢ isKnownTask r ℓ f a K :=
  (knownRuns_intro hP h).trans <|
    (exists_intro (Ψ := fun μ => knownRuns r ℓt μ f a K) μ).trans <| emp_sep.2.trans <|
      (sep_mono_left (pure_intro hlt)).trans <|
        exists_intro (Ψ := fun ℓt => iprop(⌜ℓt < ℓ⌝ ∗ ∃ μ, knownRuns r ℓt μ f a K)) ℓt

end Known

end Lantana.HeapLang.Examples.Task
