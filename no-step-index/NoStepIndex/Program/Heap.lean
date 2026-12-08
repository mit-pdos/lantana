/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI
public import Iris.ProofMode

/-! # The heap interface of the program logic

The points-to assertion and the interpretation of the physical heap, as an interface over an
arbitrary separation logic with a basic update. Like the registry (`Inv/Registry.lean`), it is
first-order ghost state: the program logic for a concrete language is developed over this
interface, and the tower provides the model (`Tower/Heap.lean`), in the base algebra `B` of its
world. A heap is a function from locations to optional values; `none` is an unallocated
location. A derived law: separately held points-to assertions are at different locations
(`HeapG.pointsTo_ne`). -/

@[expose] public section

namespace NoStepIndex
open Iris BI

/-- Heaps as functions; `none` is an unallocated location. -/
abbrev Heap (Loc Val : Type _) := Loc → Option Val

/-- The heap `σ` with the content of `l` replaced by `o`. -/
noncomputable def Heap.set {Loc Val : Type _} (σ : Heap Loc Val) (l : Loc) (o : Option Val) :
    Heap Loc Val :=
  open Classical in fun l' => if l' = l then o else σ l'

theorem Heap.set_self {Loc Val : Type _} (σ : Heap Loc Val) (l : Loc) (o : Option Val) :
    σ.set l o l = o := by
  simp [Heap.set]

theorem Heap.set_of_ne {Loc Val : Type _} (σ : Heap Loc Val) {l l' : Loc} (o : Option Val)
    (h : l' ≠ l) : σ.set l o l' = σ l' := by
  simp [Heap.set, h]

/-- Points-to assertions for locations `Loc` holding values `Val`.

* `heapInterp σ`: the physical heap is `σ` (held by the state interpretation).
* `pointsTo l v`: exclusive ownership of location `l`, which holds `v`. -/
class HeapG (PROP : Type _) [BI PROP] [BIUpdate PROP] (Loc Val : outParam (Type _)) where
  heapInterp : Heap Loc Val → PROP
  pointsTo : Loc → Val → PROP
  pointsTo_lookup {σ : Heap Loc Val} {l : Loc} {v : Val} :
    heapInterp σ ∗ pointsTo l v ⊢ ⌜σ l = some v⌝
  pointsTo_exclusive {l : Loc} {v w : Val} : pointsTo l v ∗ pointsTo l w ⊢ False
  heap_update {σ : Heap Loc Val} {l : Loc} {v : Val} (w : Val) :
    heapInterp σ ∗ pointsTo l v ⊢ |==> (heapInterp (σ.set l (some w)) ∗ pointsTo l w)
  heap_alloc {σ : Heap Loc Val} {l : Loc} (v : Val) : σ l = none →
    heapInterp σ ⊢ |==> (heapInterp (σ.set l (some v)) ∗ pointsTo l v)

namespace HeapG

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Loc Val : Type _} [HeapG PROP Loc Val]

/-- Points-to assertions held separately are at different locations (from exclusivity). -/
theorem pointsTo_ne {l l' : Loc} {v w : Val} :
    pointsTo (PROP := PROP) l v ∗ pointsTo l' w ⊢ ⌜l ≠ l'⌝ :=
  (BI.imp_intro (pure_elim_right fun h => by
    subst h
    exact pointsTo_exclusive.trans false_elim)).trans pure_imp.2

end HeapG

end NoStepIndex
