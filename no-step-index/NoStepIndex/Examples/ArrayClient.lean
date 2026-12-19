module

public import NoStepIndex.HeapLang.Lib.Array
public import NoStepIndex.HeapLang.Lib.Par
public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Sig.Standard

/-! # An array read by two threads

A client of the array library (`HeapLang/Lib/Array.lean`) and of parallel composition
(`HeapLang/Lib/Par.lean`): it makes the array `a` of the doubles of `0`, `1`, `2` by
`arrayInit #3 double`, clones it into `b`, reads `a[1] + b[2]` and `a[2] + b[1]` in two threads in
parallel, frees both arrays and returns the sum of the two reads, `12` (`arrayClient_spec`). The
calls of `double` are given to `arrayInit` as the family of their weakest preconditions
(`double_wp`). Each thread holds half of each array (`l ↦∗{.own (Qp.half 1)} vs`, a fractional
proposition) and reads at an offset (`gwp_load_offset`); the first thread's postcondition is stored
in the invariant of its handle, so it is a code, written `code(…)`, whose leaves are the native
codes of the halves of the arrays, which have the least rank. The halves make the whole arrays
again, which are freed. The client is closed at the standard signature with the tokens of the
threads (`arraySig`), and is adequate from every state.

## Main statements
`double_wp`, `arrayClient_spec`, `arrayClient_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.ArrayClient
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open HeapLang.Array HeapLang.Par

/-- The double of an integer. -/
def double : Val := hl_val(λ i, i + i)

/-- Make the array of the doubles of `0`, `1`, `2`, clone it, read the two arrays in two threads
in parallel, free them, and return the sum of the reads. -/
def arrayClient : Exp := hl(
  let a := &arrayInit #3 &double;
  let b := &arrayClone a #3;
  let r := ((!(a +ₗ #1) + !(b +ₗ #2)) ‖ (!(a +ₗ #2) + !(b +ₗ #1)));
  &arrayFree a #3;
  &arrayFree b #3;
  fst(r) + snd(r))

/-- The array that `arrayInit #3 double` makes: the doubles of `0`, `1`, `2`. -/
abbrev doubles : List Val := [hl_val(#0), hl_val(#2), hl_val(#4)]

section Specs

variable {S : Sig}

/-- The weakest preconditions of the calls `double #i`, for `i` below `n`, each returning
`#(i + i)`: the precondition of `arrayInit #n double`. -/
theorem double_wp {G : S.Know} (E : NSet Name) (n : Nat) :
    ⊢ [∗list] i ∈ List.range n,
      WP hl(&double #(i : Nat)) @ G ; E {{ v, ⌜v = hl_val(#((i : Int) + (i : Int)))⌝ }} := by
  refine BigSepL.bigSepL_intro (P := iprop(emp)) fun k _ _ => ?_
  iintro -
  wp_rec
  wp_pures
  ipureintro
  rfl

variable [Component (GenMap TokenR) S.Base]

/-- The client returns `12`, at every knowledge. -/
theorem arrayClient_spec : {{ emp }} arrayClient {{ v, RET v; ⌜v = hl_val(#12)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold arrayClient
  wp_apply arrayInit_spec (fun i v => iprop(⌜v = hl_val(#((i : Int) + (i : Int)))⌝)) ⊤ 3 double
    (by decide) $$ [] with %a %vs ⟨%hlen, Ha, Hvs⟩
  · iapply double_wp
  icases BigSepL.bigSepL_pure_intro $$ Hvs with %hvs
  iclear Hvs
  obtain ⟨x₀, x₁, x₂, rfl⟩ : ∃ x₀ x₁ x₂, vs = [x₀, x₁, x₂] := by
    match vs, hlen with
    | [x₀, x₁, x₂], _ => exact ⟨x₀, x₁, x₂, rfl⟩
  have h₀ := hvs 0 x₀ rfl
  have h₁ := hvs 1 x₁ rfl
  have h₂ := hvs 2 x₂ rfl
  simp at h₀ h₁ h₂
  subst h₀ h₁ h₂
  wp_pures
  wp_apply arrayClone_spec ⊤ a (DFrac.own 1) doubles 3 rfl (by decide) $$ Ha with %b ⟨Hb, Ha⟩
  wp_pures
  icases Ha with ⟨Ha₁, Ha₂⟩
  icases Hb with ⟨Hb₁, Hb₂⟩
  wp_smart_apply wp_par
    (fun v => code(⌜v = hl_val(#6)⌝ ∗ a ↦∗{.own (Qp.half 1)} doubles ∗
      b ↦∗{.own (Qp.half 1)} doubles))
    (fun v => iprop(⌜v = hl_val(#6)⌝ ∗ a ↦∗{.own (Qp.half 1)} doubles ∗
      b ↦∗{.own (Qp.half 1)} doubles))
    $$ [Ha₁ Hb₁ Ha₂ Hb₂] with %v₁ %v₂ ⟨⟨%h₁, Ha₁, Hb₁⟩, %h₂, Ha₂, Hb₂⟩
  · isplitl [Ha₁ Hb₁]
    · wp_pures
      wp_apply gwp_load_offset (off := 2) rfl $$ Hb₁
      iintro Hb₁
      wp_pures
      wp_apply gwp_load_offset (off := 1) rfl $$ Ha₁
      iintro Ha₁
      wp_pures
      iframe
      ipureintro
      rfl
    · wp_pures
      wp_apply gwp_load_offset (off := 1) rfl $$ Hb₂
      iintro Hb₂
      wp_pures
      wp_apply gwp_load_offset (off := 2) rfl $$ Ha₂
      iintro Ha₂
      wp_pures
      iframe
      ipureintro
      rfl
  subst h₁ h₂
  icombine Ha₁ Ha₂ as Ha
  icombine Hb₁ Hb₂ as Hb
  wp_pures
  wp_apply arrayFree_spec ⊤ a doubles 3 rfl $$ Ha with -
  wp_pures
  wp_apply arrayFree_spec ⊤ b doubles 3 rfl $$ Hb with -
  wp_pures
  iapply HΦ
  ipureintro
  rfl

end Specs

/-! ## Closed -/

/-- The standard signature with the tokens of the threads. -/
abbrev arraySig : Sig := heapSig (ExtRes := GenMap TokenR)

/-- The client is safe from every state and returns `12`. -/
theorem arrayClient_adequate (σ : State) : Adequate arrayClient σ (fun v => v = hl_val(#12)) :=
  Sig.triple_adequacy (S := arraySig) arrayClient_spec σ

end Examples.ArrayClient
end NoStepIndex

end
