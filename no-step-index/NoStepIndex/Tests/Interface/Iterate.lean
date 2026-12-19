module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Ambient

/-! # A function given with its triple, at every signature

A specification that takes the specification of a function, as Iris writes it: a triple in its
precondition, a proposition at the knowledge `G` of the specification
(`HeapLang/Sig/Notation.lean`, a triple in a proposition).

- `iter f n x` applies `f` to `x`, `n` times, in a loop whose argument is the call of `f`. From
  the triple of `f`, which adds one to a natural number, `iter f n m` returns `m + n`
  (`iter_spec`): the triple is applied inside the coinduction of the loop and under the bind of
  the loop's argument.
- The triple of a function at `G` is found from the triple claim that `G` holds
  (`incr_triple`, by `Sig.known_wp_triple`): the claim of `incr`, known by its first step
  (`incr_known`), gives the triple at what is known, which `iter` takes (`main_wp`), and from
  every state the client returns `#3` (`main_adequate`, at every signature).

The converse does not hold: a knowledge `G` is a proposition at each claim, and the triple at `G`
of a program that runs no claim holds whatever `G` holds. At the knowledge that holds no claim,
`fun _ => iprop(False)`, the triple of `incr` holds, by its pure steps, and the claim is `False`.
A claim is known from a step of its program into its weakest precondition at every generated
knowledge (`Sig.known_intro_pure_step_triple`), not from a triple at one knowledge.

## Main statements
`iter_spec`, `incr_known`, `incr_triple`, `main_wp`, `main_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Iterate
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val State)
open HeapLangNotation
open scoped Sig
open Tests.ProgramLogic.Knowledge.Ambient (incr)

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

/-- The triple claim of `incr` at `m`: from a natural number, it returns its successor. -/
abbrev incrClaim (m : Int) : S.Claim :=
  S.tripleClaim ⊤ hl(v(&incr) #m) code(⌜0 ≤ m⌝) fun v => code(⌜v = hl_val(#((m + 1 : Int)))⌝)

/-- The claim of `incr` is known at every argument, by its first step. -/
theorem incr_known (m : Int) : ⊢ known(incrClaim (S := S) m) := by
  refine Sig.known_intro_pure_step_triple fun G _ => ?_
  iintro - %_
  wp_pures
  ipureintro
  rfl

/-- The triple claims of `incr` that the knowledge `G` holds give its triple at `G`, at every
argument. -/
theorem incr_triple {G : S.Know} :
    (□ ∀ m : Int, known[G](incrClaim m)) ⊢
      □ ∀ m : Int, {{ ⌜0 ≤ m⌝ }} hl(v(&incr) #m) @ G ; ⊤
        {{ v, RET v; ⌜v = hl_val(#((m + 1 : Int)))⌝ }} := by
  iintro #Hc !> %m !> %Φ %hm HΦ
  ihave Hm := Hc $$ %m
  wp_apply Sig.known_wp_triple $$ Hm [] [HΦ]
  · ipureintro
    exact hm
  · iexact HΦ

/-- The client: `incr` applied three times from `#0`. -/
def main : Exp := hl(v(&iter) v(&incr) #3 #0)

/-- The client returns `#3`, from the known claims of `incr`. -/
theorem main_wp : ⊢ WP main {{ v, ⌜v = hl_val(#3)⌝ }} := by
  unfold main
  ihave Hf := incr_triple (S := S) (G := S.known) $$ []
  · iintro !> %m
    iapply incr_known
  wp_apply iter_spec incr 3 0 (by omega) $$ [Hf] with %v %hv
  · iframe Hf
    ipureintro
    omega
  ipureintro
  exact hv

/-- From every state, at every signature, the client returns `#3`. -/
theorem main_adequate (S : Sig) (σ : State) : Adequate main σ (fun v => v = hl_val(#3)) :=
  Sig.wp_adequacy (main_wp (S := S)) σ

end Tests.Interface.Iterate
end NoStepIndex

end
