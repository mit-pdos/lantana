module

public import Iris.BI
public import Iris.ProofMode
public import Iris.Algebra.Frac

/-! # The heap interface of the program logic

The points-to assertion and the interpretation of the physical heap (`HeapG`), as an interface
over any separation logic with a basic update: like the registry (`Model/Inv/Registry.lean`), it
is ghost state behind an interface, which the program logic of a language uses and the tower
models (`Model/Heap/HeapTower.lean`). A heap is a function from locations to optional values. The
points-to assertion is fractional; only the whole one, at the fraction `1`, writes the location
and is obtained by allocation. The derived laws: lookup, exclusivity, split and combine. -/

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

/-- Fractional points-to assertions for locations `Loc` holding values `Val`, and the physical
heap. -/
class HeapG (PROP : Type _) [BI PROP] [BIUpdate PROP] (Loc Val : outParam (Type _)) where
  /-- The physical heap is `σ`. -/
  heapInterp : Heap Loc Val → PROP
  /-- The fraction `q` of location `l`, which holds `v`. -/
  pointsToFrac : Loc → Qp → Val → PROP
  /-- Lookup: any fraction of a location reads its content in the heap. -/
  pointsToFrac_lookup {σ : Heap Loc Val} {l : Loc} {q : Qp} {v : Val} :
    heapInterp σ ∗ pointsToFrac l q v ⊢ ⌜σ l = some v⌝
  /-- A fraction of a location is valid (at most `1`). -/
  pointsToFrac_valid {l : Loc} {q : Qp} {v : Val} : pointsToFrac l q v ⊢ ⌜✓ q⌝
  /-- Two fractions of one location agree on its content. -/
  pointsToFrac_agree {l : Loc} {q₁ q₂ : Qp} {v v' : Val} :
    pointsToFrac l q₁ v ∗ pointsToFrac l q₂ v' ⊢ ⌜v = v'⌝
  /-- Fractions of one location with one content split and combine. -/
  pointsToFrac_add {l : Loc} {q₁ q₂ : Qp} {v : Val} :
    pointsToFrac l (q₁ + q₂) v ⊣⊢ pointsToFrac l q₁ v ∗ pointsToFrac l q₂ v
  /-- Update: the whole of a location writes it. -/
  heap_update {σ : Heap Loc Val} {l : Loc} {v : Val} (v' : Val) :
    heapInterp σ ∗ pointsToFrac l 1 v ⊢ |==> (heapInterp (σ.set l (some v')) ∗ pointsToFrac l 1 v')
  /-- Allocation: an unallocated location is allocated, with the whole of it. -/
  heap_alloc {σ : Heap Loc Val} {l : Loc} (v : Val) : σ l = none →
    heapInterp σ ⊢ |==> (heapInterp (σ.set l (some v)) ∗ pointsToFrac l 1 v)

namespace HeapG

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Loc Val : Type _} [HeapG PROP Loc Val]

/-- The whole points-to assertion: exclusive ownership of location `l`, which holds `v` (the
fraction `1`). -/
abbrev pointsTo (l : Loc) (v : Val) : PROP := pointsToFrac l 1 v

variable {σ : Heap Loc Val} {l l' : Loc} {q q₁ q₂ : Qp} {v v' : Val}

theorem pointsTo_lookup : heapInterp σ ∗ pointsTo (PROP := PROP) l v ⊢ ⌜σ l = some v⌝ :=
  pointsToFrac_lookup

theorem pointsToFrac_valid_2 :
    pointsToFrac (PROP := PROP) l q₁ v ∗ pointsToFrac l q₂ v' ⊢ ⌜✓ (q₁ + q₂) ∧ v = v'⌝ := by
  refine (and_intro pointsToFrac_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact pointsToFrac_add.2.trans <| pointsToFrac_valid.trans <| pure_mono fun h => ⟨h, rfl⟩

theorem pointsToFrac_combine :
    pointsToFrac (PROP := PROP) l q₁ v ∗ pointsToFrac l q₂ v' ⊢
      pointsToFrac l (q₁ + q₂) v ∗ ⌜v = v'⌝ := by
  refine (and_intro pointsToFrac_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact pointsToFrac_add.2.trans (sep_emp.2.trans (sep_mono_right (pure_intro rfl)))

theorem pointsTo_exclusive_frac : pointsTo (PROP := PROP) l v ∗ pointsToFrac l q v' ⊢ False :=
  pointsToFrac_valid_2.trans <| pure_elim' fun ⟨h, _⟩ => by
    have := q.2
    simp only [Iris.Qp.valid_iff, Iris.Qp.val_add, Iris.Qp.val_one] at h
    grind

theorem pointsTo_exclusive : pointsTo (PROP := PROP) l v ∗ pointsTo l v' ⊢ False :=
  pointsTo_exclusive_frac

theorem pointsTo_split :
    pointsTo (PROP := PROP) l v ⊣⊢
      pointsToFrac l (1 : Qp).half v ∗ pointsToFrac l (1 : Qp).half v := by
  have h := pointsToFrac_add (PROP := PROP) (l := l) (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
    (v := v)
  rwa [Iris.Qp.half_add_half] at h

theorem pointsTo_combine (h : q₁ + q₂ = 1) :
    pointsToFrac (PROP := PROP) l q₁ v ∗ pointsToFrac l q₂ v' ⊢ pointsTo l v ∗ ⌜v = v'⌝ := by
  have e := pointsToFrac_combine (PROP := PROP) (l := l) (q₁ := q₁) (q₂ := q₂) (v := v) (v' := v')
  rwa [h] at e

theorem pointsTo_ne : pointsTo (PROP := PROP) l v ∗ pointsTo l' v' ⊢ ⌜l ≠ l'⌝ :=
  (BI.imp_intro (pure_elim_right fun h => by
    subst h
    exact pointsTo_exclusive.trans false_elim)).trans pure_imp.2

end HeapG

end NoStepIndex

end
