module

public import NoStepIndex.Examples.EvenOdd

/-! # A re-entrant callback

`count f n` counts `n` down to `0` through its callback: it returns `0` at `0`, else one more
than what `f` returns at `n - 1`. Its specification takes that of the callback as Iris writes it,
the persistent triple of `f` at every integer, in its precondition (`count_spec`). The callback
`step` re-enters `count`: `step n` is `count step n`, so `step 4` returns `4` (`step_wp`,
`step_adequate`).

Iris proves the specification of `step` at every integer by Löb induction, `iLöb as "IH"`, the
hypothesis under a later at every integer, which the β-step of `step` strips before
`count_spec` takes it as the triple of the callback. Here the claims of `step` at every integer
are introduced together, by its β-step, at a knowledge `G` that holds each of them
(`known_cofix_map_pure_step` of `Examples/EvenOdd.lean`); the claims `G` holds give the triple of
the callback at `G` (`Sig.known_wp`), and `step_known` is that family of claims. The coinduction
hypothesis of `wp_cofix` would not serve: it is a weakest precondition against the hypotheses of
the coinduction, not the triple at `G` that `count_spec` takes.

## Main statements
`count_spec`, `step_known`, `step_wp`, `step_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Reentrant
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig
open Examples.EvenOdd (known_cofix_map_pure_step)

/-- `0` at `0`, else one more than what the callback `f` returns at `n - 1`. -/
def count : Val := hl_val(λ f n, if n = #0 then #0 else f (n - #1) + #1)

/-- The callback that re-enters `count`: `step n` is `count step n`. -/
def step : Val := hl_val(rec s n := v(&count) s n)

variable {S : Sig}

/-- From the triple of the callback `f` at every integer, which returns its argument, `count f n`
returns `n`. -/
theorem count_spec (f : Val) (n : Int) {G : S.Know} {E : NSet Name} :
    {{ □ ∀ m : Int, {{ True }} hl(v(&f) #m) @ G ; E {{ v, RET v; ⌜v = hl_val(#m)⌝ }} }}
      hl(v(&count) v(&f) #n) @ G ; E {{ v, RET v; ⌜v = hl_val(#n)⌝ }} := by
  wp_start
  iintro %Φ #Hf HΦ
  wp_rec
  by_cases hn : n = 0
  · subst hn
    wp_pures
    iapply HΦ
    ipureintro
    rfl
  · wp_pures
    wp_apply Hf with %v %hv
    subst hv
    wp_pures
    iapply HΦ
    ipureintro
    rw [Int.sub_add_cancel]

/-- The claims of `step` at every integer are known together, by its β-step into `count`: the
claims at a knowledge `G` that holds them give the triple of the callback at `G`. -/
theorem step_known (n : Int) :
    ⊢ known(WP hl(v(&step) #n) {{ v, ⌜v = hl_val(#n)⌝ }}) := by
  refine known_cofix_map_pure_step (α := Int) (E := fun _ => ⊤) (e := fun n => hl(v(&step) #n))
    (e' := fun n => hl(v(&count) v(&step) #n)) (p := fun n v => code(⌜v = hl_val(#n)⌝))
    (fun G _ hself n => ?_) (fun n => by pure_step) n
  iintro -
  wp_apply count_spec step n $$ [] with %v %hv
  · iintro !> %m !> %Φ - HΦ
    ihave Hc := hself m $$ []
    · iempintro
    wp_apply Sig.known_wp $$ Hc [HΦ]
    iexact HΦ
  ipureintro
  exact hv

/-- `step 4` returns `4`. -/
theorem step_wp : ⊢ WP hl(v(&step) #4) {{ v, ⌜v = hl_val(#4)⌝ }} := by
  ihave Hc := step_known (S := S) 4
  wp_apply Sig.known_wp $$ Hc with %v %hv
  ipureintro
  exact hv

/-- From every state, `step 4` returns `4`. -/
theorem step_adequate (σ : State) :
    Adequate hl(v(&step) #4) σ (fun v => v = hl_val(#4)) :=
  Sig.wp_adequacy (step_wp (S := heapSig)) σ

end Examples.Reentrant
end NoStepIndex

end
