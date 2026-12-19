module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # A re-entrant callback

`count f n` counts `n` down through its callback `f`, whose triple at every integer is in its
precondition, as Iris writes it (`count_spec`); the callback `step` re-enters `count`. Iris proves
`step` by Löb induction; here its claims at every integer are introduced together, by its β-step,
at a knowledge that holds each of them (`step_known`, by `Sig.known_cofix_map_pure_step`), and they
give the triple of the callback at that knowledge. The hypothesis of `wp_cofix` would not serve, as
it is not the triple that `count_spec` takes. `step 4` returns `4` from every state
(`step_adequate`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Reentrant
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

/-- `0` at `0`, else one more than what the callback `f` returns at `n - 1`. -/
def count : Val := hl_val(λ f n, if n = #0 then #0 else f (n - #1) + #1)

/-- The callback that re-enters `count`: `step n` is `count step n`. -/
def step : Val := hl_val(rec s n := &count s n)

variable {S : Sig}

theorem count_spec (f : Val) (n : Int) {G : S.Know} {E : NSet Name} :
    {{ □ ∀ m : Int, {{ True }} hl(&f #m) @ G ; E {{ v, RET v; ⌜v = hl_val(#m)⌝ }} }}
      hl(&count &f #n) @ G ; E {{ v, RET v; ⌜v = hl_val(#n)⌝ }} := by
  wp_start
  iintro %Φ #Hf HΦ
  wp_rec
  by_cases hn : n = 0
  · subst hn
    wp_pures
    iapply HΦ
    ipureintro
    rfl
  · wp_smart_apply Hf with %v %rfl
    wp_pures
    iapply HΦ
    ipureintro
    rw [Int.sub_add_cancel]

theorem step_known :
    ∀ n : Int, ⊢ known(WP hl(&step #n) {{ v, ⌜v = hl_val(#n)⌝ }}) := by
  refine Sig.known_cofix_map_pure_step (e' := fun n : Int => hl(&count &step #n))
    (fun G _ hself n => ?_) (fun n => by pure_step)
  iintro -
  wp_apply count_spec $$ [] with %v %hv
  · iintro !> %m !> %Φ - HΦ
    ihave Hc := hself m
    wp_apply Sig.known_wp $$ Hc HΦ
  ipureintro
  exact hv

theorem step_spec (n : Int) {G : S.Know} [S.Generated G] :
    {{ emp }} hl(&step #n) @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#n)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  ihave Hc := step_known n
  wp_apply Sig.known_wp $$ Hc with %v %hv
  iapply HΦ
  ipureintro
  exact hv

theorem step_adequate (σ : State) :
    Adequate hl(&step #4) σ (fun v => v = hl_val(#4)) :=
  Sig.triple_adequacy (step_spec (S := heapSig) 4) σ

end Examples.Reentrant
end NoStepIndex

end
