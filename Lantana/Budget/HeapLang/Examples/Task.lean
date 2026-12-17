/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Task
public import Lantana.Budget.HeapLang.ProofMode
public import Lantana.Budget.Core.Ranks

/-! # Stored tasks, with units

The stored task of `Lantana.HeapLang.Examples.Task` for tasks of a depth `d`:
`taskAt X Lt d f a K` asks a unit of the depth `d` at the layer `Lt` for each obligation of the
thread's bill, where the plain file asks fuel at a measure, and `isTask r X ℓ d f a K` is the
floor at the rank `r` of `taskAt` at a layer below `ℓ`; both are monotone in the family `X`. The
task queue stores its tasks so; the hand-off stores known claims
(`Lantana.Budget.HeapLang.Examples.TaskClaims`). See `docs/budget.md`, §8. -/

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

end Lantana.HeapLang.Examples.Task.Budgeted
