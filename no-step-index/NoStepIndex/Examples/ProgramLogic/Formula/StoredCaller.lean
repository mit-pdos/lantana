module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.HeapLang.Tactics

/-! # A stored function whose precondition is a claim

The function `caller` calls its argument at `#()`. Its claim at every argument `k` is a triple
whose precondition is a known call claim about `k`:
`{{ known(WP k #() {{ v, v = #42 }}) }} caller k {{ v, v = #42 }}` (`callerClaim`), which a claim
with no precondition does not state. The claim is known by the first step of `caller` and a run of
the claim of its precondition (`caller_known`). A cell holds a function with its claims at every
argument (`callerCell`); the client stores `caller` in the cell, loads it and calls it with the
callback `answer`, whose known claim is the precondition (`main_wp`), and from every state the
client returns `#42` (`main_safe`). The consequence rule discharges the precondition with a
resource (`known_callClaim_of_answer`, `Theory.known_consequence_triple`): with the known claim of
`answer`, the claim of a caller at `answer` is a claim with no precondition, which runs by
`Theory.known_wp` (`call_answer_wp`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.StoredCaller
open Formula.World Iris.Std.LawfulSet
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- The postcondition "the result is `#42`". -/
abbrev answerPost : Val → Code level := fun v => Code.pure (v = hl_val(#42))

/-- The claim of a callback `k`: the call `k #()` returns `#42`. -/
abbrev callbackClaim (k : Val) : CallClaim :=
  World.callClaim NSet.univ hl(v(&k) #()) answerPost

/-- The claim of a caller `f` at the argument `k`: from the known claim of the callback `k`, the
call `f k` returns `#42`. -/
abbrev callerClaim (f k : Val) : CallClaim :=
  World.tripleClaim NSet.univ hl(v(&f) v(&k)) (Code.call (callbackClaim k)) answerPost

/-- The function that calls its argument at `#()`. -/
def caller : Val := hl_val(λ k, k #())

/-- The callback that returns `#42`. -/
def answer : Val := hl_val(λ _, #42)

/-- The cell of a caller: `l` holds a value with its claims at every argument. -/
abbrev callerCell (l : Loc) : Code level := makeCell l Val callerClaim

/-- The caller is known at every argument: after its first step, the claim of the precondition at
the generated knowledge runs through the licence. -/
theorem caller_known (k : Val) : ⊢ World.known (callerClaim caller k) := by
  refine theory.known_intro_pure_step_triple purePrimStep_beta fun G _ => ?_
  iintro - HK
  wp_expr_simp
  iapply gwp_run (E := NSet.univ) (e := hl(v(&k) #())) CallSpec.le_union_left subset_refl rfl
  isplitl [HK]
  · iexact HK
  · iintro %v Hv
    iexact Hv

/-- The callback is known: after its first step it returns `#42`. -/
theorem answer_known : ⊢ World.known (callbackClaim answer) := by
  refine theory.known_intro_pure_step purePrimStep_beta fun G _ => ?_
  iintro -
  wp_expr_simp
  iapply gwp_value
  ipureintro
  rfl

/-- The client: store `caller` in a cell it allocates, load it, and call it with the callback
`answer`. -/
def main : Exp := hl(let r := ref(#()); r ← v(&caller); (!r) v(&answer))

/-- The client returns `#42`: the triple of the function loaded from the cell runs from the known
claim of the callback, its precondition (`Theory.known_wp_wand_triple`). -/
theorem main_wp : ⊢ wp NSet.univ main (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  unfold main
  wp_bind
  iapply gwp_alloc
  iintro %l Hl
  wp_pures
  wp_bind
  iapply gwp_store $$ Hl
  iintro Hl
  wp_pures
  imod (callerCell l).handle_alloc World.known NSet.univ $$ [Hl] with #Hinv
  · iexists caller
    isplitl [Hl]
    · iexact Hl
    · imodintro
      iintro %k
      iapply caller_known k
  wp_bind
  imod (callerCell l).handle_acc World.known (NSet.subset_univ _) $$ Hinv
      with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  iapply theory.known_wp_wand_triple (E := NSet.univ) (e := hl(v(&f) v(&answer)))
    (p := Code.call (callbackClaim answer)) (q := answerPost)
  isplitl []
  · iapply Hf $$ %answer
  isplitl []
  · iapply answer_known
  · iintro %v %hv
    ipureintro
    exact hv

/-- From every state no thread gets stuck, and the main thread returns `#42`. -/
theorem main_safe (σ : State) : Adequate main σ (fun v => v = hl_val(#42)) :=
  pwp_adequacy_heap main_wp

/-! ## The consequence on the precondition -/

/-- The consequence rule on the precondition (`Theory.known_consequence_triple`): the known claim
of the callback `answer`, as the resource, gives the precondition of a caller at `answer`, so its
claim is the claim with no precondition of the call `f answer`. -/
theorem known_callClaim_of_answer (f : Val) :
    World.known (callbackClaim answer) ∗ World.known (callerClaim f answer) ⊢
      World.known (World.callClaim NSet.univ hl(v(&f) v(&answer)) answerPost) :=
  theory.known_consequence_triple subset_refl fun G hG => by
    iintro ⟨HR, -⟩
    imodintro
    isplitl [HR]
    · iapply hG.known_le $$ HR
    · iintro %v Hv
      imodintro
      iexact Hv

/-- A caller at `answer` returns `#42`, by its claim with no precondition (`Theory.known_wp`). -/
theorem call_answer_wp (f : Val) :
    World.known (callerClaim f answer) ⊢
      wp NSet.univ hl(v(&f) v(&answer)) (fun v => iprop(⌜v = hl_val(#42)⌝)) :=
  emp_sep.2.trans <| (sep_mono_left answer_known).trans <| (known_callClaim_of_answer f).trans <|
    theory.known_wp NSet.univ hl(v(&f) v(&answer)) answerPost

end Formula.StoredCaller
end NoStepIndex

end
