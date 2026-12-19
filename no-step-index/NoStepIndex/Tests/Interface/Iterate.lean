module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # A function given with its triple, at every signature

A specification that takes the specification of a function, as Iris writes it: a triple in its
precondition, a proposition at the knowledge `G` of the specification
(`HeapLang/Sig/Notation.lean`, a triple in a proposition). `iter f n x` applies `f` to `x`, `n`
times, in a loop whose argument is the call of `f`. From the triple of `f`, which adds one to a
natural number, `iter f n m` returns `m + n` (`iter_spec`): the triple is applied inside the
coinduction of the loop and under the bind of the loop's argument.

## Main statements
`iter_spec` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Iterate
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val State)
open HeapLangNotation
open scoped Sig

variable {S : Sig}

/-- Apply `f` to `x`, `n` times. -/
def iter : Val := hl_val(rec iter f n x := if n = #0 then x else iter f (n - #1) (f x))

/-- From the triple of `f` at every natural number, which it returns plus one, `iter f n m`
returns `m + n` at a natural number `m`: the triple applied in the loop, at the argument of the
next iteration. -/
theorem iter_spec (f : Val) (n m : Int) (hn : 0 ≤ n) {G : S.Know} {E : NSet Name} :
    {{ (□ ∀ k : Int, {{ ⌜0 ≤ k⌝ }} hl(v(&f) #k) @ G ; E
          {{ v, RET v; ⌜v = hl_val(#((k + 1 : Int)))⌝ }}) ∗ ⌜0 ≤ m⌝ }}
      hl(v(&iter) v(&f) #n #m) @ G ; E {{ v, RET v; ⌜v = hl_val(#((m + n : Int)))⌝ }} := by
  wp_start
  iintro %Φ ⟨#Hf, %hm⟩ HΦ
  wp_cofix as IH generalizing! %n %m
  wp_rec
  wp_pures
  by_cases h0 : n = 0
  · subst h0
    isimp only [decide_true]
    wp_pures
    iapply HΦ
    ipureintro
    simp
  · isimp only [h0, decide_false]
    wp_pures
    wp_apply Hf $$ [] with %v %hv
    · ipureintro
      exact hm
    subst hv
    wp_pures
    iapply IH $$ [] [] [HΦ]
    · ipureintro
      omega
    · ipureintro
      omega
    iintro %v %hv
    iapply HΦ
    ipureintro
    rw [hv]
    congr 2
    omega

end Tests.Interface.Iterate
end NoStepIndex

end
