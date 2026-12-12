module

public import Iris.BI
public import Iris.ProofMode
public import Iris.Algebra.Frac
public import Iris.BI.Lib.Fractional

/-! # The heap interface of the program logic

The points-to assertion and the interpretation of the physical heap, as an interface over an
arbitrary separation logic with a basic update. Like the registry (`Model/Inv/Registry.lean`), it is
ghost state behind an interface: the program logic for a concrete language is developed over this
interface, and the tower provides the model (`Model/Heap/HeapTower.lean`), as first-order ghost
state, a component of the base algebra `B` of its world. A heap is a function from locations to
optional values; `none` is an unallocated location.

The points-to assertion is fractional: `pointsToFrac l q v` owns the fraction `q : Qp` (Iris-Lean's
positive rationals) of the location `l`, which holds `v`, and `pointsTo l v` is the whole of it,
the fraction `1`. Any fraction reads the location (`HeapG.pointsToFrac_lookup`); fractions of one
location agree on its content (`HeapG.pointsToFrac_agree`), split and combine
(`HeapG.pointsToFrac_add`, a `Fractional` instance of Iris-Lean, so that the proof mode splits and
combines them) and are at most `1` (`HeapG.pointsToFrac_valid`); only the whole points-to
assertion writes the location (`HeapG.heap_update`) and is obtained by allocation
(`HeapG.heap_alloc`). Derived laws: lookup and exclusivity of the whole points-to assertion
(`HeapG.pointsTo_lookup`, `HeapG.pointsTo_exclusive`, and `HeapG.pointsTo_exclusive_frac` against
any fraction), separately held points-to assertions are at different locations
(`HeapG.pointsTo_ne`), the combination of two fractions with the equality of their values
(`HeapG.pointsToFrac_combine`, and `HeapG.pointsTo_combine` when they add up to `1`), and the
whole as two halves (`HeapG.pointsTo_split`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI

/-- Heaps as functions; `none` is an unallocated location. -/
abbrev Heap (Loc Val : Type _) := Loc → Option Val

/-- The heap `σ` with the content of `l` replaced by `o`. -/
noncomputable def Heap.set {Loc Val : Type _} (σ : Heap Loc Val) (l : Loc) (o : Option Val) :
    Heap Loc Val :=
  open Classical in fun l' => if l' = l then o else σ l'

/-- The replaced content is read back. -/
theorem Heap.set_self {Loc Val : Type _} (σ : Heap Loc Val) (l : Loc) (o : Option Val) :
    σ.set l o l = o := by
  simp [Heap.set]

/-- The other locations are unchanged. -/
theorem Heap.set_of_ne {Loc Val : Type _} (σ : Heap Loc Val) {l l' : Loc} (o : Option Val)
    (h : l' ≠ l) : σ.set l o l' = σ l' := by
  simp [Heap.set, h]

/-- Fractional points-to assertions for locations `Loc` holding values `Val`.

* `heapInterp σ`: the physical heap is `σ` (held by the state interpretation).
* `pointsToFrac l q v`: ownership of the fraction `q` of location `l`, which holds `v`; the whole
  location is the fraction `1` (`pointsTo`).

Any fraction reads the location; fractions agree on the value, split and combine, and are at most
`1`; the update and the allocation are at the fraction `1`. -/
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
  pointsToFrac_agree {l : Loc} {q₁ q₂ : Qp} {v w : Val} :
    pointsToFrac l q₁ v ∗ pointsToFrac l q₂ w ⊢ ⌜v = w⌝
  /-- Fractions of one location with one content split and combine. -/
  pointsToFrac_add {l : Loc} {q₁ q₂ : Qp} {v : Val} :
    pointsToFrac l (q₁ + q₂) v ⊣⊢ pointsToFrac l q₁ v ∗ pointsToFrac l q₂ v
  /-- Update: the whole of a location writes it. -/
  heap_update {σ : Heap Loc Val} {l : Loc} {v : Val} (w : Val) :
    heapInterp σ ∗ pointsToFrac l 1 v ⊢ |==> (heapInterp (σ.set l (some w)) ∗ pointsToFrac l 1 w)
  /-- Allocation: an unallocated location is allocated, with the whole of it. -/
  heap_alloc {σ : Heap Loc Val} {l : Loc} (v : Val) : σ l = none →
    heapInterp σ ⊢ |==> (heapInterp (σ.set l (some v)) ∗ pointsToFrac l 1 v)

namespace HeapG

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Loc Val : Type _} [HeapG PROP Loc Val]

/-- The whole points-to assertion: exclusive ownership of location `l`, which holds `v` (the
fraction `1`). -/
abbrev pointsTo (l : Loc) (v : Val) : PROP := pointsToFrac l 1 v

variable {σ : Heap Loc Val} {l l' : Loc} {q q₁ q₂ : Qp} {v w : Val}

/-- Lookup: the heap holds the content of an owned location. -/
theorem pointsTo_lookup : heapInterp σ ∗ pointsTo (PROP := PROP) l v ⊢ ⌜σ l = some v⌝ :=
  pointsToFrac_lookup

/-- Two fractions of one location: their sum is at most `1`, and they agree on the value. -/
theorem pointsToFrac_valid_2 :
    pointsToFrac (PROP := PROP) l q₁ v ∗ pointsToFrac l q₂ w ⊢ ⌜✓ (q₁ + q₂) ∧ v = w⌝ := by
  refine (and_intro pointsToFrac_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact pointsToFrac_add.2.trans <| pointsToFrac_valid.trans <| pure_mono fun h => ⟨h, rfl⟩

/-- Two fractions of one location combine into their sum, with the equality of their values. -/
theorem pointsToFrac_combine :
    pointsToFrac (PROP := PROP) l q₁ v ∗ pointsToFrac l q₂ w ⊢
      pointsToFrac l (q₁ + q₂) v ∗ ⌜v = w⌝ := by
  refine (and_intro pointsToFrac_agree .rfl).trans (pure_elim_left fun e => ?_)
  subst e
  exact pointsToFrac_add.2.trans (sep_emp.2.trans (sep_mono_right (pure_intro rfl)))

/-- The whole points-to assertion excludes every fraction of the same location. -/
theorem pointsTo_exclusive_frac : pointsTo (PROP := PROP) l v ∗ pointsToFrac l q w ⊢ False :=
  pointsToFrac_valid_2.trans <| pure_elim' fun ⟨h, _⟩ => by
    have := q.2
    simp only [Iris.Qp.valid_iff, Iris.Qp.val_add, Iris.Qp.val_one] at h
    grind

/-- The whole points-to assertion is exclusive. -/
theorem pointsTo_exclusive : pointsTo (PROP := PROP) l v ∗ pointsTo l w ⊢ False :=
  pointsTo_exclusive_frac

/-- The whole points-to assertion as two halves. -/
theorem pointsTo_split :
    pointsTo (PROP := PROP) l v ⊣⊢
      pointsToFrac l (1 : Qp).half v ∗ pointsToFrac l (1 : Qp).half v := by
  have h := pointsToFrac_add (PROP := PROP) (l := l) (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
    (v := v)
  rwa [Iris.Qp.half_add_half] at h

/-- Two fractions of one location that add up to `1` combine into the whole points-to assertion,
with the equality of their values (for instance the two halves of `pointsTo_split`, by
`Qp.half_add_half 1`). -/
theorem pointsTo_combine (h : q₁ + q₂ = 1) :
    pointsToFrac (PROP := PROP) l q₁ v ∗ pointsToFrac l q₂ w ⊢ pointsTo l v ∗ ⌜v = w⌝ := by
  have e := pointsToFrac_combine (PROP := PROP) (l := l) (q₁ := q₁) (q₂ := q₂) (v := v) (w := w)
  rwa [h] at e

/-- Points-to assertions held separately are at different locations (from exclusivity). -/
theorem pointsTo_ne : pointsTo (PROP := PROP) l v ∗ pointsTo l' w ⊢ ⌜l ≠ l'⌝ :=
  (BI.imp_intro (pure_elim_right fun h => by
    subst h
    exact pointsTo_exclusive.trans false_elim)).trans pure_imp.2

/-- The fractions of a location with a value are fractional (Iris-Lean's `Fractional`), so that
the proof mode splits and combines them. -/
instance fractional_pointsToFrac (l : Loc) (v : Val) :
    Fractional (fun q => pointsToFrac (PROP := PROP) l q v) :=
  ⟨fun _ _ => pointsToFrac_add⟩

/-- A fraction of a location with a value, as a fractional assertion at that fraction. -/
instance asFractional_pointsToFrac (l : Loc) (q : Qp) (v : Val) {ioΦ ioq} :
    AsFractional (pointsToFrac (PROP := PROP) l q v) ioΦ (fun q => pointsToFrac l q v) ioq q :=
  ⟨.rfl, fractional_pointsToFrac l v⟩

end HeapG

end NoStepIndex

end
