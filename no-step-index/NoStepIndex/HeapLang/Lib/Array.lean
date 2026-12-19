module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Arrays in the heap

Iris-Lean's array library (`Iris.HeapLang.Lib.Array`) at a signature `S`, statement by statement,
on the array points-to `l ↦∗{dq} vs` (`HeapLang/Array.lean`). `arrayFree l n` frees the `n`
locations of an array (`arrayFree_spec`); `arrayCopyTo dst src n` copies the `n` elements of the
array at `src`, at any fraction, to the array at `dst` (`arrayCopyTo_spec`); `arrayClone l n`
allocates `n` locations and copies the array at `l` there (`arrayClone_spec`); `arrayInit n f`
allocates `n` locations and stores at the location `i` the result of `f #i`, for each `i` in turn
(`arrayInitLoop_spec`, `arrayInit_spec`), whose array, when each result is the image of a datum
by a function `g`, is the image by `g` of the list of the data (`arrayInit_spec_fmap`).

Beside Iris-Lean's file: the triples are those of Iris-Lean, at every mask `E`. Those of
`arrayInit` take, as Iris-Lean's, a family of weakest preconditions of the calls of `f`, at the
knowledge `G` of the triple (`@ G ; E`); the others name no knowledge. The loops are proved by
Lean's induction on the list or the count, where Iris-Lean has `iinduction`: the induction
hypothesis is the triple of the loop at a shorter list, which `iapply` or `wp_apply` applies at the
hypotheses of the coinduction that the step of the call leaves. The test of the count of a loop is
decided by the tactics (by `omega`, from the equation of the count), where Iris-Lean rewrites it
with `decide_eq_true`: the count of `arrayFree` and of `arrayCopyTo` is generalized in the
induction with its equation to the length of the list, which Iris-Lean substitutes. Iris-Lean has
no total forms of these triples (`twp_array_*`), and the logic has no stuckness: a triple is at a
mask alone.

## Main statements
`arrayFree_spec`, `arrayCopyTo_spec`, `arrayClone_spec`, `arrayInitLoop_spec`, `arrayInit_spec`,
`arrayInit_spec_fmap` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Array
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val Loc)
open HeapLangNotation
open scoped Sig

/-- Free the `n` locations of the array at `ptr`, one by one. -/
def arrayFree : Val := hl_val(
  rec freeN ptr n :=
    if n ≤ #(0 : Int) then #()
    else (free(ptr); freeN (ptr +ₗ #1) (n - #1)))

/-- Copy the `n` elements of the array at `src` to the array at `dst`, one by one. -/
def arrayCopyTo : Val := hl_val(
  rec copyTo dst src n :=
    if n ≤ #(0 : Int) then #()
    else (dst ← !src; copyTo (dst +ₗ #1) (src +ₗ #1) (n - #1)))

/-- A copy of the `n` elements of the array at `src` at `n` new locations. -/
def arrayClone : Val := hl_val(
  λ src n,
    let dst := allocn(n, #());
    &arrayCopyTo dst src n;
    dst)

/-- `arrayInitLoop src i n f` stores `f #i`, `f #(i + 1)`, …, `f #(n - 1)` at the locations `i`,
`i + 1`, …, `n - 1` of the array `src`. -/
def arrayInitLoop : Val := hl_val(
  rec loop src i n f :=
    if i = n then #()
    else (src +ₗ i ← f i; loop src (i + #1) n f))

/-- An array of `n` new locations whose location `i` holds `f #i`. -/
def arrayInit : Val := hl_val(
  λ n f,
    let src := allocn(n, #());
    &arrayInitLoop src #(0 : Int) n f;
    src)

/-- The location after `l + i`. -/
private theorem loc_add_ofNat_succ (l : Loc) (i : Nat) : l + (i + 1) = l + i + (1 : Int) := by
  ext
  change l.n + ((i + 1 : Nat) : Int) = (l.n + (i : Int)) + (1 : Int)
  omega

/-- The location `l + 0` is `l`. -/
private theorem loc_add_nat_zero (l : Loc) : l + (0 : Nat) = l := by
  ext
  change l.n + ((0 : Nat) : Int) = l.n
  omega

section Specs

variable {S : Sig}

/-- `arrayFree l n` frees the array of `n` elements at `l`. -/
theorem arrayFree_spec (E : NSet Name) (l : Loc) (vs : List Val) (n : Int)
    (hn : n = vs.length) :
    {{ l ↦∗ vs }} hl(&arrayFree #l #n) @ E {{ RET hl_val(#()); True }} := by
  induction vs generalizing l n with
  | nil =>
    simp only [List.length_nil] at hn
    wp_start
    iintro %Φ - HΦ
    wp_rec
    wp_pures
    iapply HΦ $$ [//]
  | cons w vs ih =>
    simp only [List.length_cons] at hn
    wp_start
    iintro %Φ Hl HΦ
    icases array_cons.1 $$ Hl with ⟨Hw, Hl⟩
    wp_rec
    wp_pures
    wp_free
    wp_pures
    iapply ih (l + (1 : Int)) (n - 1) (by omega) $$ Hl HΦ

/-- `arrayCopyTo dst src n` copies the array of `n` elements at `src`, at any fraction, to the
array of `n` elements at `dst`. -/
theorem arrayCopyTo_spec (E : NSet Name) (dst src : Loc) (vdst vsrc : List Val) (dq : DFrac)
    (n : Int) (hdst : (vdst.length : Int) = n) (hsrc : (vsrc.length : Int) = n) :
    {{ dst ↦∗ vdst ∗ src ↦∗{dq} vsrc }} hl(&arrayCopyTo #dst #src #n) @ E
    {{ RET hl_val(#()); dst ↦∗ vsrc ∗ src ↦∗{dq} vsrc }} := by
  induction vdst generalizing dst src vsrc n with
  | nil =>
    cases vsrc with
    | cons _ _ => simp at hdst hsrc; omega
    | nil =>
      simp only [List.length_nil] at hdst
      wp_start
      iintro %Φ ⟨Hdst, Hsrc⟩ HΦ
      wp_rec
      wp_pures
      iapply HΦ $$ [$]
  | cons v₁ vdst ih =>
    cases vsrc with
    | nil => simp at hdst hsrc; omega
    | cons v₂ vsrc =>
      simp only [List.length_cons] at hdst hsrc
      wp_start
      iintro %Φ ⟨Hdst, Hsrc⟩ HΦ
      icases array_cons.1 $$ Hdst with ⟨Hv₁, Hdst⟩
      icases array_cons.1 $$ Hsrc with ⟨Hv₂, Hsrc⟩
      wp_rec
      wp_pures
      wp_load
      wp_store
      wp_pures
      wp_apply ih (dst + (1 : Int)) (src + (1 : Int)) vsrc (n - 1) (by omega) (by omega)
        $$ [$Hdst $Hsrc] with ⟨Hdst, Hsrc⟩
      iapply HΦ
      iframe

/-- `arrayClone l n` returns a new array that holds the `n` elements of the array at `l`, read at
any fraction. -/
theorem arrayClone_spec (E : NSet Name) (l : Loc) (dq : DFrac) (vs : List Val) (n : Int)
    (hvs : (vs.length : Int) = n) (hn : 0 < n) :
    {{ l ↦∗{dq} vs }} hl(&arrayClone #l #n) @ E
    {{ l', RET hl_val(#l'); l' ↦∗ vs ∗ l ↦∗{dq} vs }} := by
  wp_start
  iintro %Φ Hl HΦ
  wp_rec
  wp_alloc dst with Hdst
  wp_pures
  wp_apply arrayCopyTo_spec E dst l (List.replicate n.toNat hl_val(#())) vs dq n
    (by simp; omega) hvs $$ [$Hdst $Hl] with ⟨Hdst, Hl⟩
  wp_pures
  iapply HΦ
  iframe

section ArrayInit

variable {G : S.Know} (Q : Nat → Val → S.iProp)

/-- `arrayInitLoop l i n f`, for `n = i + k`, stores the results `vs` of the calls `f #j`, for
`j` from `i` to `n - 1`, at the locations `l + j`, given the weakest preconditions of the calls
with the postconditions `Q j`. -/
theorem arrayInitLoop_spec (E : NSet Name) (l : Loc) (i k : Nat) (n : Int) (f : Val)
    (hn : n = i + k) :
    {{ (l + i) ↦∗ List.replicate k hl_val(#()) ∗
        [∗list] j ∈ List.range' i k, WP hl(&f #(j : Nat)) @ G ; E {{ Q j }} }}
      hl(&arrayInitLoop #l #i #n &f) @ G ; E
    {{ vs, RET hl_val(#()); ⌜vs.length = k⌝ ∗ (l + i) ↦∗ vs ∗
        [∗list] j ↦ v ∈ vs, Q (i + j) v }} := by
  induction k generalizing i with
  | zero =>
    simp only [List.replicate_zero, List.range'_zero]
    wp_start
    iintro %Φ ⟨Hl, -⟩ HΦ
    wp_rec
    wp_pures
    iapply HΦ $$ %([] : List Val)
    iframe Hl
    imodintro
    isplit
    · ipureintro; rfl
    · iapply BigSepL.bigSepL_nil.2
      itrivial
  | succ k ih =>
    wp_start
    iintro %Φ ⟨Hl, Hf⟩ HΦ
    rw [List.replicate_succ, List.range'_succ]
    icases array_cons.1 $$ Hl with ⟨Hl, HSl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hf with ⟨Hf, HSf⟩
    wp_rec
    wp_pures
    wp_bind (&f #(i : Nat))
    iapply gwp_wand
    iframe Hf
    iintro %v Hv
    wp_store
    wp_pures
    rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega]
    wp_apply ih (i + 1) (by omega) $$ [HSl HSf] with %vs ⟨%hlen, HSl, Hvs⟩
    · rw [loc_add_ofNat_succ]
      iframe
    iapply HΦ $$ %(v :: vs)
    ieval (simp only [loc_add_ofNat_succ]) at HSl
    ieval (simp only [show ∀ j, i + 1 + j = i + (j + 1) from fun j => by omega]) at Hvs
    iframe Hl HSl
    isplitl []
    · ipureintro; simp [hlen]
    · iapply BigSepL.bigSepL_cons.2
      iframe

/-- `arrayInit n f`, for `n` positive, returns a new array of the results `vs` of the calls
`f #i`, for `i` from `0` to `n - 1`, given the weakest preconditions of the calls with the
postconditions `Q i`. -/
theorem arrayInit_spec (E : NSet Name) (n : Int) (f : Val) (hn : 0 < n) :
    {{ [∗list] i ∈ List.range n.toNat, WP hl(&f #(i : Nat)) @ G ; E {{ Q i }} }}
      hl(&arrayInit #n &f) @ G ; E
    {{ l vs, RET hl_val(#l); ⌜(vs.length : Int) = n⌝ ∗ l ↦∗ vs ∗
        [∗list] k ↦ v ∈ vs, Q k v }} := by
  wp_start
  iintro %Φ Hf HΦ
  wp_rec
  wp_alloc src with Hl
  wp_pures
  wp_apply arrayInitLoop_spec Q E src 0 n.toNat n f (by omega) $$ [Hl Hf]
    with %vs ⟨%hlen, Hl, Hvs⟩
  · rw [loc_add_nat_zero, List.range_eq_range']
    iframe
  wp_pures
  iapply HΦ $$ %src %vs
  ieval (simp only [loc_add_nat_zero]) at Hl
  isimp only [Nat.zero_add] at Hvs
  iframe Hl Hvs
  ipureintro
  omega

end ArrayInit

section ArrayInitFmap

variable {G : S.Know} {α : Type _} (g : α → Val) (Q : Nat → α → S.iProp)

/-- The witnesses of a list of existentials whose elements are images by `g`. -/
private theorem bigSepL_exists_eq {vs : List Val} :
    ([∗list] k ↦ v ∈ vs, ∃ x, ⌜v = g x⌝ ∗ Q k x) ⊢
      ∃ xs, ⌜vs = xs.map g⌝ ∗ [∗list] k ↦ x ∈ xs, Q k x := by
  induction vs generalizing Q with
  | nil =>
    refine .trans ?_ (exists_intro ([] : List _))
    exact emp_sep.2.trans (sep_mono (pure_intro rfl) .rfl)
  | cons v vs ih =>
    refine (sep_mono_right (ih _)).trans <| sep_exists_left.1.trans <| exists_elim fun xs => ?_
    refine sep_exists_right.1.trans <| exists_elim fun x => ?_
    refine pure_elim (v = g x) (sep_elim_left.trans sep_elim_left) fun hv => ?_
    refine pure_elim (vs = xs.map g) (sep_elim_right.trans sep_elim_left) fun hvs => ?_
    refine .trans ?_ (exists_intro (Ψ := fun ys =>
      iprop(⌜v :: vs = List.map g ys⌝ ∗ ([∗list] k ↦ z ∈ ys, Q k z))) (x :: xs))
    refine (sep_mono sep_elim_right sep_elim_right).trans <| emp_sep.2.trans <|
      sep_mono (pure_intro ?_) .rfl
    simp [hv, hvs]

/-- `arrayInit n f`, for `n` positive, when the result of each call `f #i` is the image by `g` of
a datum `x` with `Q i x`: the array is the image by `g` of the list of the data. -/
theorem arrayInit_spec_fmap (E : NSet Name) (n : Int) (f : Val) (hn : 0 < n) :
    {{ [∗list] i ∈ List.range n.toNat,
        WP hl(&f #(i : Nat)) @ G ; E {{ v, ∃ x, ⌜v = g x⌝ ∗ Q i x }} }}
      hl(&arrayInit #n &f) @ G ; E
    {{ l xs, RET hl_val(#l); ⌜(xs.length : Int) = n⌝ ∗ l ↦∗ xs.map g ∗
        [∗list] k ↦ x ∈ xs, Q k x }} := by
  wp_start
  iintro %Φ Hf HΦ
  wp_apply arrayInit_spec (fun i v => iprop(∃ x, ⌜v = g x⌝ ∗ Q i x)) E n f hn $$ Hf
    with %l %vs ⟨%hlen, Hl, Hvs⟩
  icases bigSepL_exists_eq g Q $$ Hvs with ⟨%xs, %heq, Hxs⟩
  subst heq
  iapply HΦ $$ %l %xs
  iframe Hl Hxs
  ipureintro
  simpa using hlen

end ArrayInitFmap

end Specs

end HeapLang.Array
end NoStepIndex

end
