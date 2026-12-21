module

public import NoStepIndex.HeapLang.Basic

/-! # HeapLang: the array points-to

Iris-Lean's points-to of an array (`Iris/HeapLang/DerivedLaws.lean`) and its laws, under its names:
`l ↦∗{dq} vs` is the fraction `dq` of each location `l + i`, which holds the element `i` of `vs`.
An array lives in the base, so it has the least rank (`HasRank.array`), where Iris-Lean's is
`Timeless`, and an invariant stores it. The array of `n` copies of a value is what the allocation
of `n` locations gives (`pointsTo_seq_array`, `allocCells_toSeq_pointsTo`).

## Main statements
`array`, `array_app`, `array_cons`, `update_array`, `update_array_read`, `HasRank.array`,
`pointsTo_seq_array` -/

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

instance HasRank.array (l : Loc) (dq : DFrac) (vs : List Val) :
    HasRank (l ↦∗{dq} vs : iProp B GF) Rank.zero := by
  unfold NoStepIndex.array; infer_instance

theorem array_nil : (l ↦∗{dq} [] : iProp B GF) ⊣⊢ emp := .rfl

theorem array_singleton : (l ↦∗{dq} [v] : iProp B GF) ⊣⊢ l ↦{dq} v := by
  unfold array
  refine BigSepL.bigSepL_singleton.trans (.of_eq ?_)
  rw [show l + 0 = l from loc_add_zero l]

theorem array_app :
    (l ↦∗{dq} (vs ++ ws) : iProp B GF) ⊣⊢ l ↦∗{dq} vs ∗ (l + vs.length) ↦∗{dq} ws := by
  unfold array
  refine BigSepL.bigSepL_append.trans ?_
  refine (sep_congr_right (.of_eq ?_))
  refine BigSepL.bigSepL_eq_of_forall_eq <| @fun k x => ?_
  congr 1; ext
  change l.n + ((k + vs.length : Nat) : Int) = (l.n + (vs.length : Int)) + (k : Int)
  omega

theorem array_cons :
    (l ↦∗{dq} (v :: vs) : iProp B GF) ⊣⊢ l ↦{dq} v ∗ (l + (1 : Int)) ↦∗{dq} vs := by
  unfold array
  refine BigSepL.bigSepL_cons.trans ?_
  refine sep_congr (.of_eq ?_) (.of_eq (BigSepL.bigSepL_eq_of_forall_eq @fun k x => ?_))
  · rw [show l + 0 = l from loc_add_zero l]
  · congr 1; ext; change l.n + (k + 1 : Nat) = (l.n + 1) + k; omega

/-- `iframe` at an array with a head frames its head and tail (Iris-Lean's `frameArrayCons`). -/
instance (priority := high) frame_array_cons {R Q : iProp B GF}
    [h : Frame false R iprop(l ↦{dq} v ∗ (l + (1 : Int)) ↦∗{dq} vs) Q] :
    Frame false R (l ↦∗{dq} (v :: vs)) Q where
  frame := h.frame.trans array_cons.2

theorem update_array {off : Nat} (h : vs[off]? = some v) :
    (l ↦∗{dq} vs : iProp B GF) ⊢ (l + off) ↦{dq} v ∗
      ∀ v', (l + off) ↦{dq} v' -∗ l ↦∗{dq} vs.set off v' :=
  BigSepL.bigSepL_insert_acc h

private theorem set_getElem?_self {off : Nat} (h : vs[off]? = some v) : vs.set off v = vs := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hlt

theorem update_array_read {off : Nat} (h : vs[off]? = some v) :
    (l ↦∗{dq} vs : iProp B GF) ⊢ (l + off) ↦{dq} v ∗ ((l + off) ↦{dq} v -∗ l ↦∗{dq} vs) := by
  refine (update_array h).trans ?_
  refine sep_mono_right ?_
  refine (forall_elim v).trans (wand_mono .rfl ?_)
  exact (BiEntails.of_eq (congrArg (array l dq) (set_getElem?_self h))).1

/-! ## The array of an allocation -/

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
