module

public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # Quicksort on lists in the heap

Iris-Lean's quicksort (`Iris.HeapLang.Lib.Quicksort`) at a signature `S`, statement by statement. A
list is `none()` or `some(l)` with `l` a cell holding its head and its tail; `isList v ls` says that
the value `v` is such a list of the integers `ls`, by recursion on `ls`. `append`, `partition` and
`quicksort` have Iris-Lean's specifications: `quicksort` returns a sorted permutation of its list
(`quicksort_spec`). `makeList ls` builds the list `ls` (`wp_makeList`), and `checkSorted` returns
`#true` on a sorted list (`wp_checkSorted`). The closed program `sortAndCheck ls` builds the list,
sorts it and checks it; from every state it is safe and returns `#true` (`sortAndCheck_adequate`),
by the adequacy of the weakest precondition at the standard signature `heapSig`, as Iris-Lean's by
its adequacy at `HeapLangS`.

The recursive functions are proved by the coinduction of the weakest precondition (`wp_cofix`)
where Iris-Lean has Löb induction (`iloeb`), with the same variables generalized and the hypothesis
used at the recursive call, after the step of the call. `append`, `partition` and `checkSorted`
recurse on the tail, so a structural induction on the list would serve as well; the coinduction is
kept for the proof to have Iris-Lean's shape, and because `quicksort` recurses on the two parts of
the partition, which are not tails of the list. `makeList` is a Lean function, proved by Lean's
induction on the list where Iris-Lean has `iinduction`.

Beside Iris-Lean's file: the triples are stated with no knowledge, so `wp_apply` applies them at any
knowledge and inside a coinduction; a program calls a function value `f` as `v(&f)`, where Iris-Lean
writes `&f`; `isList` is a proposition of `S.iProp` by recursion on the list, as Iris-Lean's, and
not a code, as no invariant here holds a list; its points-to assertion is `l ↦ v`, where Iris-Lean
writes `l ↦ some v`; adequacy is `Adequate e σ φ`, with no stuckness and a postcondition on the
value alone.

## Main statements
`isList`, `nil_spec`, `cons_spec`, `append_spec`, `partition_spec`, `quicksort_spec`,
`wp_makeList`, `wp_checkSorted`, `sortAndCheck_spec`, `sortAndCheck_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace HeapLang.Quicksort
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val Loc State)
open HeapLangNotation
open scoped Sig
open List

/-- The empty list. -/
def nil : Val := hl_val(λ _, none())

/-- A list with a head and a tail: a cell holding the pair, under `some`. -/
def cons : Val := hl_val(λ hd tl, some(ref((hd, tl))))

/-- The concatenation of two lists, by recursion on the first; it builds new cells. -/
def append : Val := hl_val(
  rec append l1 l2 :=
    match l1 with
    | none() => l2
    | some(x) =>
      let p := !x;
      let head := fst(p);
      let tail := snd(p);
      v(&cons) head (append tail l2))

/-- The pair of lists of the elements of `l` at most `x` and of those greater than `x`, in their
order in `l`. -/
def partition : Val := hl_val(
  rec partition x l :=
    match l with
    | none() => (none(), none())
    | some(lx) =>
      let p := !lx;
      let head := fst(p);
      let tail := snd(p);
      let part := partition x tail;
      if head ≤ x then
        (v(&cons) head (fst(part)), snd(part))
      else
        (fst(part), v(&cons) head (snd(part))))

/-- Sort a list: partition the tail by the head, sort the two parts, and join them around the
head. -/
def quicksort : Val := hl_val(
  rec quicksort l :=
    match l with
    | none() => l
    | some(x) =>
      let p := !x;
      let head := fst(p);
      let tail := snd(p);
      let part := v(&partition) head tail;
      let a := quicksort (fst(part));
      let b := quicksort (snd(part));
      let e := v(&cons) head b;
      v(&append) a e)

/-- The program that builds the list `ls`. -/
def makeList : List Int → Exp
  | [] => hl(v(&nil) #())
  | l :: ls => hl(let vls := &(makeList ls); v(&cons) #l vls)

/-- Check that a list is sorted, given the previous element (`none()` at the start): `#true` when
each element is at least the one before it. -/
def checkSorted : Val := hl_val(
  rec check acc l :=
    match l with
    | none() => #true
    | some(x) =>
      let p := !x;
      let head := fst(p);
      let tail := snd(p);
      let ok :=
        (match acc with
         | none() => #true
         | some(v) => v ≤ head);
      ok && check (some(head)) tail)

section Predicates

variable {S : Sig}

/-- The value `v` is a list in the heap of the integers `ls`: `none()` for `[]`, and `some(l)` with
`l` holding the head and a list of the tail for `x :: xs`. -/
def isList (v : Val) : List Int → S.iProp
  | [] => iprop(⌜v = hl_val(none())⌝)
  | x :: xs => iprop(∃ (l : Loc) (tl : Val), ⌜v = hl_val(some(#l))⌝ ∗
      l ↦ hl_val((#x, &tl)) ∗ isList tl xs)

/-- The empty list. -/
theorem isList_nil {v : Val} : isList (S := S) v [] ⊣⊢ iprop(⌜v = hl_val(none())⌝) := .rfl

/-- A list with a head and a tail. -/
theorem isList_cons {v : Val} {x : Int} {xs : List Int} :
    isList (S := S) v (x :: xs) ⊣⊢ iprop(∃ (l : Loc) (tl : Val), ⌜v = hl_val(some(#l))⌝ ∗
      l ↦ hl_val((#x, &tl)) ∗ isList tl xs) := .rfl

end Predicates

section Specs

variable {S : Sig}

/-- `nil` returns the empty list. -/
theorem nil_spec : {{ emp }} hl(v(&nil) #()) {{ v, RET v; isList v [] }} := by
  wp_start
  iintro %Φ - HΦ
  wp_rec
  wp_pures
  iapply HΦ
  iapply isList_nil.2
  itrivial

/-- `cons x l` returns the list `x :: ls` of a list `l` of `ls`. -/
theorem cons_spec (x : Int) (l : Val) (ls : List Int) :
    {{ isList l ls }} hl(v(&cons) #x v(&l)) {{ v, RET v; isList v (x :: ls) }} := by
  wp_start
  iintro %Φ Hl HΦ
  wp_rec
  wp_alloc l' with Hl'
  wp_pures
  iapply HΦ
  rw [isList]
  iexists _, _
  iframe
  itrivial

/-- `append` returns the concatenation of two lists. -/
theorem append_spec (l1 : Val) (ls1 : List Int) (l2 : Val) (ls2 : List Int) :
    {{ isList l1 ls1 ∗ isList l2 ls2 }} hl(v(&append) v(&l1) v(&l2))
    {{ v, RET v; isList v (ls1 ++ ls2) }} := by
  wp_start
  iintro %Φ ⟨Hl1, Hl2⟩ HΦ
  wp_cofix as IH generalizing %l1 %ls1 %Φ
  wp_rec
  cases ls1 with
  | nil =>
    simp only [isList, List.nil_append]
    icases Hl1 with %rfl
    wp_pures
    iapply HΦ $$ Hl2
  | cons x xs =>
    icases isList_cons $$ Hl1 with ⟨%l, %tl, %rfl, Hpt, Hl⟩
    wp_load
    wp_pures
    wp_apply IH $$ Hl Hl2 with %v Hl
    wp_apply cons_spec $$ Hl with %v' Hv'
    rw [List.cons_append]
    iapply HΦ $$ Hv'

/-- `partition x l` returns the lists of the elements of `ls` at most `x` and of those greater
than `x`. -/
theorem partition_spec (x : Int) (l : Val) (ls : List Int) :
    {{ isList l ls }} hl(v(&partition) #x v(&l))
    {{ l1 l2, RET hl_val((&l1, &l2));
      isList l1 (ls.filter (· ≤ x)) ∗ isList l2 (ls.filter (x < ·)) }} := by
  wp_start
  iintro %Φ Hl HΦ
  wp_cofix as IH generalizing %l %ls %Φ
  wp_rec
  cases ls with
  | nil =>
    simp only [isList]
    icases Hl with %rfl
    wp_pures
    iapply HΦ
    simp only [filter_nil, isList]
    itrivial
  | cons hd ls =>
    icases isList_cons $$ Hl with ⟨%l', %tl, %rfl, Hpt, Hl⟩
    wp_load
    wp_pures
    wp_apply IH $$ Hl with %l1 %l2 ⟨Hl1, Hl2⟩
    by_cases h : hd ≤ x
    · wp_pures
      wp_apply cons_spec $$ Hl1 with %v Hv
      wp_pures
      iapply HΦ
      rw [filter_cons_of_pos (by simpa using h), filter_cons_of_neg (by simpa using h)]
      iframe
    · wp_pures
      wp_apply cons_spec $$ Hl2 with %v Hv
      wp_pures
      iapply HΦ
      rw [filter_cons_of_neg (by simpa using h), filter_cons_of_pos (by simpa using h)]
      iframe

/-- `quicksort` returns a sorted permutation of its list. -/
theorem quicksort_spec (l : Val) (ls : List Int) :
    {{ isList l ls }} hl(v(&quicksort) v(&l))
    {{ l' ls', RET l'; isList l' ls' ∗ ⌜Pairwise LE.le ls'⌝ ∗ ⌜ls ~ ls'⌝ }} := by
  wp_start
  iintro %Φ Hl HΦ
  wp_cofix as IH generalizing %l %ls %Φ
  wp_rec
  cases ls with
  | nil =>
    simp only [isList]
    icases Hl with %rfl
    wp_pures
    iapply HΦ $$ %_ %([])
    simp only [isList]
    itrivial
  | cons head tail =>
    icases isList_cons $$ Hl with ⟨%l', %tl, %rfl, Hpt, Hl⟩
    wp_load
    wp_pures
    wp_apply partition_spec $$ Hl with %l1 %l2 ⟨Hl1, Hl2⟩
    wp_pures
    wp_apply IH $$ Hl1 with %l1' %ls1' ⟨Hl1, %_, %_⟩
    wp_pures
    wp_apply IH $$ Hl2 with %l2' %ls2' ⟨Hl2, %_, %_⟩
    wp_pures
    wp_apply cons_spec $$ Hl2 with %v Hcons
    wp_pures
    wp_apply append_spec $$ [$Hl1 $Hcons] with %v' Hv'
    iapply HΦ
    iframe Hv'
    isplit <;> ipureintro
    · have : ls2'.all (head < ·) := by grind
      grind [pairwise_cons]
    · grind [filter_append_perm]

/-- `makeList ls` returns a list of `ls`. -/
theorem wp_makeList (l : List Int) :
    {{ emp }} (makeList l) {{ v, RET v; isList v l }} := by
  wp_start
  induction l with
  | nil =>
    iintro %Φ - HΦ
    unfold makeList
    iapply nil_spec $$ [//] HΦ
  | cons x xs ih =>
    iintro %Φ - HΦ
    unfold makeList
    wp_apply ih with %v Hv
    wp_pures
    iapply cons_spec $$ Hv HΦ

/-- `checkSorted` returns `#true` on a sorted list whose elements are at least the previous one,
if any. -/
theorem wp_checkSorted (v vacc : Val) (l : List Int) :
    {{ isList v l ∗ ⌜Pairwise (· ≤ ·) l⌝ ∗
      ⌜vacc = hl_val(none()) ∨ ∃ va : Int, vacc = hl_val(some(#va)) ∧ ∀ lv ∈ l, va ≤ lv⌝ }}
      hl(v(&checkSorted) v(&vacc) v(&v))
    {{ bv, RET bv; isList v l ∗ ⌜bv = hl_val(#true)⌝ }} := by
  wp_start
  iintro %Φ ⟨H, %hsorted, %hinv⟩ HΦ
  wp_cofix as IH generalizing %vacc %l %v %hsorted %hinv
  wp_rec
  cases l with
  | nil =>
    simp only [isList]
    icases H with %rfl
    wp_pures
    iapply HΦ
    itrivial
  | cons hd tl =>
    icases isList_cons $$ H with ⟨%loc, %tlv, %rfl, Hpt, Htl⟩
    wp_load
    obtain ⟨hhd, htl⟩ := pairwise_cons.mp hsorted
    rcases hinv with rfl | ⟨va, rfl, hva⟩
    · wp_pures
      wp_apply IH $$ %_ %tl %_ %htl %(Or.inr ⟨hd, rfl, hhd⟩) Htl with %bv ⟨Hl, %hb⟩
      iapply HΦ
      rw [isList]
      iframe
      itrivial
    · have hle : va ≤ hd := hva hd mem_cons_self
      wp_pures
      wp_apply IH $$ %_ %tl %_ %htl %(Or.inr ⟨hd, rfl, hhd⟩) Htl with %bv ⟨Hl, %hb⟩
      iapply HΦ
      rw [isList]
      iframe
      itrivial

end Specs

section Closed

/-- Build the list `l`, sort it, and check that it is sorted. -/
def sortAndCheck (l : List Int) : Exp := hl(
  let v := &(makeList l);
  let v' := v(&quicksort) v;
  v(&checkSorted) (none()) v')

/-- `sortAndCheck l` returns `#true`. -/
theorem sortAndCheck_spec {S : Sig} (l : List Int) :
    {{ True }} (sortAndCheck l) {{ RET hl_val(#true); True }} := by
  wp_start
  iintro %Φ - HΦ
  unfold sortAndCheck
  wp_apply wp_makeList with %v Hv
  wp_pures
  wp_apply quicksort_spec $$ Hv with %v' %l' ⟨Hv, %hsorted, %hperm⟩
  wp_pures
  wp_apply wp_checkSorted $$ [$Hv] with %bv ⟨-, %rfl⟩
  · itrivial
  iapply HΦ $$ [//]

/-- From every state, `sortAndCheck l` is safe and returns only `#true`, by adequacy at the
standard signature. -/
theorem sortAndCheck_adequate (l : List Int) (σ : State) :
    Adequate (sortAndCheck l) σ (fun v => v = hl_val(#true)) :=
  Sig.wp_adequacy (S := heapSig) (by iapply sortAndCheck_spec <;> itrivial) σ

end Closed

end HeapLang.Quicksort
end NoStepIndex

end
