/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Lib

/-! # Stored tasks

A stored task is the floor of its judgment over a family `X` of judgments (client code against
the library that stores it, or the plain judgment `lwpFamily`): `taskAt X ℓt μ f a K`, the run of
`f a` that discharges `K` with fuel at the layer `ℓt`, and `isTask r X ℓ f a K`, the floor at the
rank `r` of `taskAt` below the layer `ℓ`; both are monotone in `X`. The task queue
(`Lantana.HeapLang.Examples.TaskQueue`) stores its tasks so. -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Task

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-! ## Stored tasks -/

section Stored
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [FairChoices Idx]

/-- The family of the plain judgment. -/
abbrev lwpFamily : lwp.Hyp Exp Val (IProp GF) := fun (i, E, e, Φ) => lWP e @ i; E {{ Φ }}

/-- The judgment of a task `f a` that discharges `K`, in the family `X`: with the node and the
bill `G` of its thread and `μ` units of fuel at the layer `ℓt` for each of `G`, `f a` runs at
`⊤` and gives the node and the bill back. -/
def taskAt (X : lwp.Hyp Exp Val (IProp GF)) (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) :
    IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ -∗
      X (i, ⊤, hl(v(&f) v(&a)), fun rv => iprop(threadExpr i C hl(v(&rv)) ∗ thKids i G ∗
        thCarriers i G ∗ Par.kids p (K' \ K))))

omit [InvGS GF] [FairChoices Idx] in
theorem taskAt_mono {X Y : lwp.Hyp Exp Val (IProp GF)} (h : X ≤ Y) (ℓt : Layer) (μ : Measure)
    (f a : Val) (K : OblIds) : taskAt X ℓt μ f a K ⊢ taskAt Y ℓt μ f a K :=
  forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => wand_mono_right (Lattice.pi_le_iff_entails.1 h _)

/-- A task `f a` below the layer `ℓ`: its fuel is at a layer `ℓt < ℓ`, and it is stored as the
floor at `r` of its judgment in `X`. -/
def isTask (r : GF.I) (X : lwp.Hyp Exp Val (IProp GF)) (ℓ : Layer) (f a : Val) (K : OblIds) :
    IProp GF :=
  iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure, floor r (taskAt X ℓt μ f a K))

instance isTask_hasRank (r : GF.I) (X : lwp.Hyp Exp Val (IProp GF)) (ℓ : Layer) (f a : Val)
    (K : OblIds) : HasRank (isTask r X ℓ f a K) r := by
  unfold isTask; infer_instance

omit [InvGS GF] [FairChoices Idx] in
theorem isTask_mono (r : GF.I) {X Y : lwp.Hyp Exp Val (IProp GF)} (h : X ≤ Y) (ℓ : Layer)
    (f a : Val)
    (K : OblIds) : isTask r X ℓ f a K ⊢ isTask r Y ℓ f a K :=
  exists_mono fun _ => sep_mono_right <| exists_mono fun _ =>
    floor_mono (taskAt_mono h _ _ f a K)

end Stored

end Lantana.HeapLang.Examples.Task
