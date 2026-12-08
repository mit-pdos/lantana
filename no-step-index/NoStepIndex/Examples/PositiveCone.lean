/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.Antitone

/-! # The positive cone in sequence space

The worked example of §2.3 of `docs/fixed-points-of-relational-tests.md` ("note 3"), with no
real analysis.

**A Mathlib-free stand-in.** There is no Mathlib here, so `ℓ²(ℕ; ℝ)` is replaced by the finitely
supported integer sequences, represented as lists `List Int` whose missing entries are zero
(`coord u n`, the `n`-th entry). Several lists stand for one sequence (trailing zeros), but every
notion below (`dot`, the relation, the cone, the tests) depends only on the sequence. Every step
of §2.3 survives: composition uses only that products and finite sums of nonnegative numbers are
nonnegative (the sums are finite, so Cauchy–Schwarz is not needed); testing uses
`⟨u, e_n⟩ = u_n` (`dot_coordVec`); the positive presentation uses `⟨σu, e_n⟩ = ⟨u, e_{n+1}⟩`
(`dot_cons_coordVec_succ`) and induction on the coordinate index; the necessity of infinitely
many tests needs a nonzero vector orthogonal to a finite family, which in `ℓ²` comes from the
infinite dimension and here is a coordinate vector beyond the supports of the family. Only the
ordered ring structure of the scalars is used, so `ℤ` serves as well as `ℝ`.

| note §2.3 | Lean |
|---|---|
| `⟨u, v⟩` | `dot u v` |
| `u R v` iff `⟨u, v⟩ ≥ 0` | `NonnegDot u v` |
| `D = {u ∣ ∀ n, u_n ≥ 0}` | `Nonneg` (`nonneg_iff_coord`) |
| `T = {e_n}` | `CoordTests`, `coordVec n` |
| composition, testing | `nonneg_le_passes`, `passes_coordTests_le` |
| `D = C_R(D) = C_R(T)` | `anchored_nonneg`, `nonneg_eq_passes`, `nonneg_eq_passes_coordTests` |
| the unique self-dual set containing `T` | `eq_nonneg` |
| the negative cone `-D` | `Nonpos`, `nonpos_eq_passes`, `nonpos_ne_nonneg` |
| `F(X) = {u ∣ u_0 ≥ 0, σu ∈ X}`, `D = νF` | `posStep`, `nonneg_eq_gfp` |
| Corollary 2 for `F` | `passes_coordTests_le_posStep`, `anchored_gfp_posStep` |
| no finite family suffices | `exists_passes_not_nonneg`, `passes_ne_nonneg` |
-/

@[expose] public section

namespace NoStepIndex
namespace PositiveCone
open Lattice

/-! ## Sequences, the inner product and the cone -/

/-- The `n`-th entry of a finitely supported sequence; the entries beyond the list are zero. -/
def coord : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: u, n + 1 => coord u n

/-- The inner product of two finitely supported sequences. -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: u, y :: v => x * y + dot u v

/-- The relation of the note: `u` passes the test `v` iff `⟨u, v⟩ ≥ 0`. -/
def NonnegDot (u v : List Int) : Prop := 0 ≤ dot u v

/-- The positive cone `D`: all entries are nonnegative. -/
def Nonneg (u : List Int) : Prop := ∀ x ∈ u, 0 ≤ x

/-- The negative cone `-D`: all entries are nonpositive. -/
def Nonpos (u : List Int) : Prop := ∀ x ∈ u, x ≤ 0

/-- The `n`-th coordinate vector `e_n`. -/
def coordVec (n : Nat) : List Int := List.replicate n 0 ++ [1]

/-- The tests `T = {e_n ∣ n ∈ ℕ}`. -/
def CoordTests (v : List Int) : Prop := ∃ n, v = coordVec n

/-- The zero sequence has zero coordinates. -/
@[simp] theorem coord_nil (n : Nat) : coord [] n = 0 := rfl

/-- The first coordinate is the head. -/
@[simp] theorem coord_cons_zero (x : Int) (u : List Int) : coord (x :: u) 0 = x := rfl

/-- The later coordinates are those of the tail (the left shift). -/
@[simp] theorem coord_cons_succ (x : Int) (u : List Int) (n : Nat) :
    coord (x :: u) (n + 1) = coord u n := rfl

/-- The inner product with the zero sequence, on the left. -/
@[simp] theorem dot_nil_left (v : List Int) : dot [] v = 0 := rfl

/-- The inner product with the zero sequence, on the right. -/
@[simp] theorem dot_nil_right (u : List Int) : dot u [] = 0 := by cases u <;> rfl

/-- The inner product, one coordinate at a time. -/
@[simp] theorem dot_cons_cons (x y : Int) (u v : List Int) :
    dot (x :: u) (y :: v) = x * y + dot u v := rfl

/-- The inner product is symmetric. -/
theorem dot_comm (u v : List Int) : dot u v = dot v u := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih => cases v with
    | nil => simp
    | cons y v => simp [ih, Int.mul_comm]

/-- A list property of all entries, read on the coordinates (the entries beyond the list are
zero, so the property must hold at zero). -/
theorem forall_mem_iff_coord {p : Int → Prop} (hp : p 0) {u : List Int} :
    (∀ x ∈ u, p x) ↔ ∀ n, p (coord u n) := by
  induction u with
  | nil => exact ⟨fun _ _ => hp, fun _ _ h => nomatch h⟩
  | cons x u ih =>
    rw [List.forall_mem_cons, ih]
    refine ⟨fun ⟨hx, h⟩ n => ?_, fun h => ⟨h 0, fun n => h (n + 1)⟩⟩
    cases n with
    | zero => exact hx
    | succ n => exact h n

/-- The cone is the set of the sequences whose coordinates are all nonnegative. -/
theorem nonneg_iff_coord {u : List Int} : Nonneg u ↔ ∀ n, 0 ≤ coord u n :=
  forall_mem_iff_coord (Int.le_refl 0)

/-- The negative cone is the set of the sequences whose coordinates are all nonpositive. -/
theorem nonpos_iff_coord {u : List Int} : Nonpos u ↔ ∀ n, coord u n ≤ 0 :=
  forall_mem_iff_coord (p := fun x => x ≤ 0) (Int.le_refl 0)

/-- The cone, one coordinate at a time. -/
theorem nonneg_cons {x : Int} {u : List Int} : Nonneg (x :: u) ↔ 0 ≤ x ∧ Nonneg u :=
  List.forall_mem_cons

/-- The zero sequence is in the cone. -/
theorem nonneg_nil : Nonneg [] := fun _ h => nomatch h

/-- Testing against a vector supported at `n` reads the `n`-th coordinate. -/
theorem dot_replicate_append (u : List Int) (n : Nat) (c : Int) :
    dot u (List.replicate n 0 ++ [c]) = coord u n * c := by
  induction n generalizing u with
  | zero => cases u <;> simp
  | succ n ih => cases u <;> simp [List.replicate_succ, ih]

/-- `⟨u, e_n⟩ = u_n`. -/
theorem dot_coordVec (u : List Int) (n : Nat) : dot u (coordVec n) = coord u n := by
  rw [coordVec, dot_replicate_append, Int.mul_one]

/-- `⟨u, e_0⟩ = u_0`. -/
theorem dot_cons_coordVec_zero (x : Int) (u : List Int) : dot (x :: u) (coordVec 0) = x := by
  rw [dot_coordVec, coord_cons_zero]

/-- `⟨σu, e_n⟩ = ⟨u, e_{n+1}⟩`, with `σ` the left shift. -/
theorem dot_cons_coordVec_succ (x : Int) (u : List Int) (n : Nat) :
    dot (x :: u) (coordVec (n + 1)) = dot u (coordVec n) := by
  rw [dot_coordVec, dot_coordVec, coord_cons_succ]

/-- The coordinate vectors are in the cone. -/
theorem nonneg_coordVec (n : Nat) : Nonneg (coordVec n) := by
  intro x hx
  simp only [coordVec, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  omega

/-! ## Theorem 1: composition and testing -/

/-- Composition: the inner product of two members of the cone is nonnegative. -/
theorem dot_nonneg {u v : List Int} (hu : Nonneg u) (hv : Nonneg v) : 0 ≤ dot u v := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih => cases v with
    | nil => simp
    | cons y v =>
      rw [nonneg_cons] at hu hv
      rw [dot_cons_cons]
      exact Int.add_nonneg (Int.mul_nonneg hu.1 hv.1) (ih hu.2 hv.2)

/-- Admissibility: the tests are in the cone. -/
theorem coordTests_le : CoordTests ≤ Nonneg := fun _ ⟨n, e⟩ => e ▸ nonneg_coordVec n

/-- Internal compatibility (composition): every member of the cone passes every member. -/
theorem nonneg_le_passes : Nonneg ≤ passes NonnegDot Nonneg := fun _ hu _ hv => dot_nonneg hu hv

/-- Sufficiency (testing): whatever passes every coordinate vector is in the cone. -/
theorem passes_coordTests_le : passes NonnegDot CoordTests ≤ Nonneg := fun u h =>
  nonneg_iff_coord.2 fun n => dot_coordVec u n ▸ h _ ⟨n, rfl⟩

/-- The hypotheses of Theorem 1 for the cone and the coordinate vectors. -/
theorem anchored_nonneg : Anchored (passes NonnegDot) CoordTests Nonneg :=
  ⟨coordTests_le, nonneg_le_passes, passes_coordTests_le⟩

/-- The cone is self-dual: `D = C_R(D)`. -/
theorem nonneg_eq_passes : Nonneg = passes NonnegDot Nonneg :=
  anchored_nonneg.eq_apply (antitone_passes _)

/-- The cone is the dual of the coordinate vectors: `D = C_R(T)`. -/
theorem nonneg_eq_passes_coordTests : Nonneg = passes NonnegDot CoordTests :=
  anchored_nonneg.eq_apply_anchor (antitone_passes _)

/-- The cone is the unique self-dual set that contains every coordinate vector. -/
theorem eq_nonneg {X : List Int → Prop} (hT : CoordTests ≤ X) (hX : X = passes NonnegDot X) :
    X = Nonneg :=
  anchored_nonneg.eq_of_eq_apply (antitone_passes _) hT hX

/-! ## The negative cone: the anchor matters -/

/-- The negated coordinate vector `-e_n`. -/
def negCoordVec (n : Nat) : List Int := List.replicate n 0 ++ [-1]

/-- The tests `{-e_n}`. -/
def NegCoordTests (v : List Int) : Prop := ∃ n, v = negCoordVec n

/-- Theorem 1 for the negative cone, anchored by the negated coordinate vectors. -/
theorem anchored_nonpos : Anchored (passes NonnegDot) NegCoordTests Nonpos := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ x hx
    simp only [negCoordVec, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    omega
  · intro u hu v hv
    change 0 ≤ dot u v
    induction u generalizing v with
    | nil => simp
    | cons x u ih => cases v with
      | nil => simp
      | cons y v =>
        rw [Nonpos, List.forall_mem_cons] at hu hv
        rw [dot_cons_cons, ← Int.neg_mul_neg]
        exact Int.add_nonneg (Int.mul_nonneg (Int.neg_nonneg_of_nonpos hu.1)
          (Int.neg_nonneg_of_nonpos hv.1)) (ih hu.2 v hv.2)
  · intro u h
    refine nonpos_iff_coord.2 fun n => ?_
    have := h _ ⟨n, rfl⟩
    rw [NonnegDot, negCoordVec, dot_replicate_append] at this
    omega

/-- The negative cone is another self-dual set. -/
theorem nonpos_eq_passes : Nonpos = passes NonnegDot Nonpos :=
  anchored_nonpos.eq_apply (antitone_passes _)

/-- The two self-dual sets differ: `e_0` is in the cone and not in the negative cone. -/
theorem nonpos_ne_nonneg : Nonpos ≠ Nonneg := fun h => by
  have h1 : Nonpos (coordVec 0) := h ▸ nonneg_coordVec 0
  have := h1 1 (by simp [coordVec])
  omega

/-- The negative cone contains no coordinate vector, so the anchor excludes it. -/
theorem not_coordTests_le_nonpos : ¬CoordTests ≤ Nonpos := fun h => by
  have := h _ ⟨0, rfl⟩ 1 (by simp [coordVec])
  omega

/-! ## The positive presentation -/

/-- The positive operator `F(X) = {u ∣ u_0 ≥ 0, σu ∈ X}` on lists: the empty list is the zero
sequence, whose shift is itself. -/
def posStep (X : List Int → Prop) : List Int → Prop
  | [] => True
  | x :: u => 0 ≤ x ∧ X u

/-- The positive operator is monotone. -/
theorem monotone_posStep : Monotone posStep := fun _ _ h u hu =>
  match u, hu with
  | [], _ => trivial
  | _ :: _, ⟨hx, hu⟩ => ⟨hx, h _ hu⟩

/-- Every post-fixed set has only nonnegative coordinates, by induction on the coordinate
index. -/
theorem le_nonneg_of_le_posStep {X : List Int → Prop} (h : X ≤ posStep X) : X ≤ Nonneg := by
  intro u
  induction u with
  | nil => exact fun _ => nonneg_nil
  | cons x u ih => exact fun hu => nonneg_cons.2 ⟨(h _ hu).1, ih (h _ hu).2⟩

/-- The cone is a post-fixed set (in fact a fixed point). -/
theorem nonneg_le_posStep : Nonneg ≤ posStep Nonneg := fun u hu =>
  match u, hu with
  | [], _ => trivial
  | _ :: _, hu => nonneg_cons.1 hu

/-- The cone is the greatest fixed point of the positive operator. -/
theorem nonneg_eq_gfp : Nonneg = gfp posStep :=
  le_antisymm (gfp_coind nonneg_le_posStep)
    (le_nonneg_of_le_posStep (gfp_unfold_le monotone_posStep))

/-! ## Corollary 2, directly -/

/-- Composition on a post-fixed set of the positive operator, by induction on the list. -/
theorem dot_nonneg_of_le_posStep {X : List Int → Prop} (h : X ≤ posStep X) {u v : List Int}
    (hu : X u) (hv : X v) : 0 ≤ dot u v := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih => cases v with
    | nil => simp
    | cons y v =>
      have hu' := h _ hu
      have hv' := h _ hv
      rw [dot_cons_cons]
      exact Int.add_nonneg (Int.mul_nonneg hu'.1 hv'.1) (ih hu'.2 hv'.2)

/-- The tests are below the greatest fixed point: with the zero sequence they form a post-fixed
set (the tests alone do not, as `σ e_0` is zero). -/
theorem coordTests_le_gfp : CoordTests ≤ gfp posStep := by
  have hpost : (fun v => v = [] ∨ CoordTests v) ≤ posStep fun v => v = [] ∨ CoordTests v := by
    rintro _ (rfl | ⟨_ | n, rfl⟩)
    · trivial
    · exact ⟨by decide, .inl rfl⟩
    · exact ⟨Int.le_refl 0, .inr ⟨n, rfl⟩⟩
  exact fun v hv => gfp_coind hpost v (.inr hv)

/-- The greatest fixed point is internally compatible. -/
theorem gfp_le_passes : gfp posStep ≤ passes NonnegDot (gfp posStep) := fun _ hu _ hv =>
  dot_nonneg_of_le_posStep (gfp_unfold_le monotone_posStep) hu hv

/-- Corollary 2: the image of the tests is a post-fixed point of the positive operator. If `u`
passes every `e_n`, then `u_0 ≥ 0` and `σu` passes every `e_n`, as `⟨σu, e_n⟩ = ⟨u, e_{n+1}⟩`. -/
theorem passes_coordTests_le_posStep :
    passes NonnegDot CoordTests ≤ posStep (passes NonnegDot CoordTests) := by
  intro u hu
  cases u with
  | nil => trivial
  | cons x u =>
    refine ⟨?_, ?_⟩
    · have := hu _ ⟨0, rfl⟩
      rwa [NonnegDot, dot_cons_coordVec_zero] at this
    · rintro _ ⟨n, rfl⟩
      have := hu _ ⟨n + 1, rfl⟩
      rwa [NonnegDot, dot_cons_coordVec_succ] at this

/-- Corollary 2 for the cone: the greatest fixed point of the positive operator is the solution
above the coordinate vectors. -/
theorem anchored_gfp_posStep : Anchored (passes NonnegDot) CoordTests (gfp posStep) :=
  anchored_gfp coordTests_le_gfp gfp_le_passes passes_coordTests_le_posStep

/-- Corollary 2 identifies the greatest fixed point with the cone, independently of
`nonneg_eq_gfp`. -/
theorem gfp_posStep_eq_nonneg : gfp posStep = Nonneg :=
  (anchored_gfp_posStep.eq_apply_anchor (antitone_passes _)).trans
    nonneg_eq_passes_coordTests.symm

/-! ## Infinitely many tests are necessary -/

/-- The coordinates beyond a list are zero. -/
theorem coord_eq_zero_of_length_le {u : List Int} {n : Nat} (h : u.length ≤ n) :
    coord u n = 0 := by
  induction u generalizing n with
  | nil => rfl
  | cons x u ih => cases n with
    | zero => simp at h
    | succ n => exact ih (by simp at h; omega)

/-- The total length of a finite family of lists. -/
def totalLength : List (List Int) → Nat
  | [] => 0
  | v :: vs => v.length + totalLength vs

/-- Every member of a family is at most as long as the whole family. -/
theorem length_le_totalLength {v : List Int} {vs : List (List Int)} (h : v ∈ vs) :
    v.length ≤ totalLength vs := by
  induction vs with
  | nil => nomatch h
  | cons w ws ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp only [totalLength]; omega
    · have := ih h; simp only [totalLength]; omega

/-- For every finite family of tests, a sequence with a negative entry beyond their supports
passes all of them: its inner product with each of them is zero. -/
theorem exists_passes_not_nonneg (vs : List (List Int)) :
    ∃ z, (∀ v ∈ vs, NonnegDot z v) ∧ ¬Nonneg z := by
  refine ⟨List.replicate (totalLength vs) 0 ++ [-1], fun v hv => ?_, fun h => ?_⟩
  · rw [NonnegDot, dot_comm, dot_replicate_append,
      coord_eq_zero_of_length_le (length_le_totalLength hv)]
    decide
  · have := h (-1) (by simp)
    omega

/-- No finite family of tests characterizes the cone: the sequences that pass all of them do not
form the cone. -/
theorem passes_ne_nonneg (vs : List (List Int)) : passes NonnegDot (fun v => v ∈ vs) ≠ Nonneg :=
  fun e => let ⟨_, hz, hn⟩ := exists_passes_not_nonneg vs; hn (e ▸ hz)

/-- No finite family anchors the cone in Theorem 1. -/
theorem not_anchored_finite (vs : List (List Int)) :
    ¬Anchored (passes NonnegDot) (fun v => v ∈ vs) Nonneg := fun h =>
  passes_ne_nonneg vs (h.eq_apply_anchor (antitone_passes _)).symm

end PositiveCone
end NoStepIndex
