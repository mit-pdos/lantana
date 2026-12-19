module

public import NoStepIndex.HeapLang.Basic

/-! # HeapLang: the array points-to

Iris-Lean's points-to of an array (`Iris/HeapLang/DerivedLaws.lean`), at `iProp B GF` over a base
that has HeapLang's heap (`HeapLangIn B`): `l ↦∗{dq} vs` is the fraction `dq` of each location
`l + i`, which holds the element `i` of the list `vs` (`array l dq vs`), and `l ↦∗ vs` the whole of
each; the notation is scoped in `NoStepIndex.HeapLangNotation`, with that of `l ↦{dq} v`. The laws
are Iris-Lean's, under its names: the empty array, one element, a concatenation, a head and its
tail (`array_nil`, `array_singleton`, `array_app`, `array_cons`, with `iframe` at a head and its
tail, `frame_array_cons`), the access to one element, which gives the array back with that element
written (`update_array`) or as it is (`update_array_read`), the owned fractions as fractional
propositions (`array_fractional`, `asFractional_array`), and the array of `n` copies of a value
from the points-to of `n` consecutive locations (`pointsTo_seq_array`), which the allocation of `n`
locations gives (`allocCells_toSeq_pointsTo`, from the finite map that the step adds to the heap).
The instances are named as the package names its instances, by the class and the proposition:
`frame_array_cons`, `array_fractional` and `asFractional_array` are Iris-Lean's `frameArrayCons`,
`instFractionalArray` and `instAsFractionalArray`; `update_array_read`, private in Iris-Lean, is
public, as the load at an offset uses it in another file (`HeapLang/Laws.lean`). The points-to of a
cell holds a value, `l ↦ v`, where Iris-Lean's holds an option, `l ↦ some v`.

An array lives in the base, as each points-to, so it has the least rank (`HasRank.array`): an
invariant stores it, and `code(l ↦∗ vs)` is its native code. The logic has no later, so Iris-Lean's
`Timeless` instance has no counterpart. The laws of the weakest preconditions at an array, the
allocation of `n` locations and the loads and stores at an offset, are in `HeapLang/Laws.lean`
and `HeapLang/Total.lean`.

## Main statements
`array`, `array_nil`, `array_singleton`, `array_app`, `array_cons`, `frame_array_cons`,
`update_array`, `update_array_read`, `array_fractional`, `asFractional_array`, `HasRank.array`,
`pointsTo_seq_array`, `allocCells_toSeq_pointsTo` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode
open Iris.HeapLang (Loc Val loc_add_zero allocCells allocCells_succ get?_allocCells_self)
open scoped HeapLangNotation

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] [HeapLangIn B]

/-! ## The array points-to -/

/-- The array `vs` at the location `l`: the fraction `dq` of each location `l + i`, which holds the
element `i` of `vs` (Iris-Lean's `array`). -/
def array (l : Loc) (dq : DFrac) (vs : List Val) : iProp B GF :=
  iprop([∗list] i ↦ v ∈ vs, (l + i) ↦{dq} v)

namespace HeapLangNotation

/-- `l ↦∗{dq} vs`: the fraction `dq` of the array `vs` at the location `l`. -/
scoped notation:50 l:50 " ↦∗{" dq "} " vs:50 => array l dq vs
/-- `l ↦∗ vs`: the array `vs` at the location `l`, at the whole fraction. -/
scoped notation:50 l:50 " ↦∗ " vs:50 => array l (DFrac.own 1) vs

end HeapLangNotation

variable {l : Loc} {dq : DFrac} {v : Val} {vs ws : List Val}

/-- The owned fractions of an array are fractional (Iris-Lean's `instFractionalArray`). -/
instance array_fractional : Fractional (fun q => (l ↦∗{.own q} vs : iProp B GF)) := by
  unfold array; infer_instance

/-- An owned fraction of an array, as a fractional proposition (Iris-Lean's
`instAsFractionalArray`). -/
instance asFractional_array {ioΦ ioq : InOut} {q : Qp} :
    AsFractional (l ↦∗{.own q} vs : iProp B GF) ioΦ (fun q => l ↦∗{.own q} vs) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := array_fractional

/-- An array has the least rank, as each of its points-to assertions: an invariant stores it. -/
instance HasRank.array (l : Loc) (dq : DFrac) (vs : List Val) :
    HasRank (l ↦∗{dq} vs : iProp B GF) Rank.zero := by
  unfold NoStepIndex.array; infer_instance

/-- The empty array is nothing. -/
theorem array_nil : (l ↦∗{dq} [] : iProp B GF) ⊣⊢ emp := .rfl

/-- An array of one element is the points-to of its location. -/
theorem array_singleton : (l ↦∗{dq} [v] : iProp B GF) ⊣⊢ l ↦{dq} v := by
  unfold array
  refine BigSepL.bigSepL_singleton.trans (.of_eq ?_)
  rw [show l + 0 = l from loc_add_zero l]

/-- An array of a concatenation is the array of the first part and, after it, that of the
second. -/
theorem array_app :
    (l ↦∗{dq} (vs ++ ws) : iProp B GF) ⊣⊢ l ↦∗{dq} vs ∗ (l + vs.length) ↦∗{dq} ws := by
  unfold array
  refine BigSepL.bigSepL_append.trans ?_
  refine (sep_congr_right (.of_eq ?_))
  refine BigSepL.bigSepL_eq_of_forall_eq <| @fun k x => ?_
  congr 1; ext
  change l.n + ((k + vs.length : Nat) : Int) = (l.n + (vs.length : Int)) + (k : Int)
  omega

/-- An array with a head is the points-to of its location and, after it, the array of the
tail. -/
theorem array_cons :
    (l ↦∗{dq} (v :: vs) : iProp B GF) ⊣⊢ l ↦{dq} v ∗ (l + (1 : Int)) ↦∗{dq} vs := by
  unfold array
  refine BigSepL.bigSepL_cons.trans ?_
  refine sep_congr (.of_eq ?_) (.of_eq (BigSepL.bigSepL_eq_of_forall_eq @fun k x => ?_))
  · rw [show l + 0 = l from loc_add_zero l]
  · congr 1; ext; change l.n + (k + 1 : Nat) = (l.n + 1) + k; omega

/-- `iframe` at an array with a head frames its head and its tail (Iris-Lean's
`frameArrayCons`). -/
instance (priority := high) frame_array_cons {R Q : iProp B GF}
    [h : Frame false R iprop(l ↦{dq} v ∗ (l + (1 : Int)) ↦∗{dq} vs) Q] :
    Frame false R (l ↦∗{dq} (v :: vs)) Q where
  frame := h.frame.trans array_cons.2

/-- The element `off` of an array, and the array back with any value written there. -/
theorem update_array {off : Nat} (h : vs[off]? = some v) :
    (l ↦∗{dq} vs : iProp B GF) ⊢ (l + off) ↦{dq} v ∗
      ∀ v', (l + off) ↦{dq} v' -∗ l ↦∗{dq} vs.set off v' :=
  BigSepL.bigSepL_insert_acc h

/-- A list is unchanged when an element is written back where it is. -/
private theorem set_getElem?_self {off : Nat} (h : vs[off]? = some v) : vs.set off v = vs := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hlt

/-- The element `off` of an array, read: the array back as it is (`update_array` at the value read;
Iris-Lean's, private there). -/
theorem update_array_read {off : Nat} (h : vs[off]? = some v) :
    (l ↦∗{dq} vs : iProp B GF) ⊢ (l + off) ↦{dq} v ∗ ((l + off) ↦{dq} v -∗ l ↦∗{dq} vs) := by
  refine (update_array h).trans ?_
  refine sep_mono_right ?_
  refine (forall_elim v).trans (wand_mono .rfl ?_)
  exact (BiEntails.of_eq (congrArg (array l dq) (set_getElem?_self h))).1

/-! ## The array of an allocation -/

/-- The points-to of `n` consecutive locations that hold `v` are the array of `n` copies of `v`. -/
theorem pointsTo_seq_array {n : Nat} :
    ([∗list] i ∈ List.range n, (l + i) ↦{dq} v : iProp B GF) ⊢ l ↦∗{dq} List.replicate n v := by
  unfold array
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [List.range_succ, List.replicate_succ']
    refine BigSepL.bigSepL_snoc.1.trans (.trans ?_ BigSepL.bigSepL_snoc.2)
    simp only [List.length_replicate]
    exact sep_mono ih .rfl

/-- The whole points-to of the locations of the `n` cells that the allocation of `n` locations
holding `v` adds to the heap (`allocCells`) are those of `n` consecutive locations. -/
theorem allocCells_toSeq_pointsTo {n : Nat} :
    ([∗map] l' ↦ ov ∈ allocCells l n (some v), pointsTo l' (DFrac.own 1) ov : iProp B GF) ⊢
      [∗list] i ∈ List.range n, (l + i) ↦ v := by
  induction n with
  | zero => exact BigSepM.bigSepM_empty.1.trans BigSepL.bigSepL_nil.2
  | succ n ih =>
    rw [allocCells_succ, List.range_succ]
    refine (BigSepM.bigSepM_insert get?_allocCells_self).1.trans ?_
    refine .trans ?_ BigSepL.bigSepL_snoc.2
    exact sep_comm.1.trans (sep_mono ih .rfl)

end NoStepIndex

end
