module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # A stored function whose precondition is a claim, at every signature

The function `caller` calls its argument at `#()`. Its claim at every argument `k` is a triple
claim whose precondition is a known call claim about `k`:
`known({{ known(WP k #() {{ v, ⌜v = #42⌝ }}) }} caller k {{ v, ⌜v = #42⌝ }})` (`callerClaim`),
which a claim with no precondition does not state. The claim is known by the first step of
`caller`, after which the claim of its precondition runs at the generated knowledge
(`caller_known`, `Sig.known_intro_pure_step_triple`, `Sig.known_wp`). An invariant holds a cell
with a function and its claims at every argument (`callerCell`); the client stores `caller` in
the cell, loads it and calls it with the callback `answer`, whose known claim is the precondition
(`main_wp`, `Sig.known_wp_triple`), and from every state the client returns `#42`
(`main_adequate`, at every signature). The consequence discharges the precondition with a
resource (`known_callClaim_of_answer`, `Sig.known_consequence_triple`): with the known claim of
`answer`, the claim of a caller at `answer` is a claim with no precondition, which runs by
`Sig.known_wp` (`call_answer_wp`).

## Main statements
`caller_known`, `main_wp`, `main_adequate`, `known_callClaim_of_answer` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.StoredCaller
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

variable {S : Sig}

/-- The claim of a callback `k`: the call `k #()` returns `#42`. -/
abbrev callbackClaim (k : Val) : S.Claim :=
  S.callClaim ⊤ hl(v(&k) #()) fun v => code(⌜v = hl_val(#42)⌝)

/-- The claim of a caller `f` at the argument `k`: from the known claim of the callback `k`, the
call `f k` returns `#42`. -/
abbrev callerClaim (f k : Val) : S.Claim :=
  S.tripleClaim ⊤ hl(v(&f) v(&k)) known(callbackClaim k) fun v => code(⌜v = hl_val(#42)⌝)

/-- The function that calls its argument at `#()`. -/
def caller : Val := hl_val(λ k, k #())

/-- The callback that returns `#42`. -/
def answer : Val := hl_val(λ _, #42)

/-- The namespace of the cell. -/
abbrev callerN : Namespace := nroot.@"caller"

/-- The cell of a caller: `l` holds a function with its claims at every argument. -/
abbrev callerCell (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ ∀ k : Val, known(callerClaim f k))

/-- The caller is known at every argument: after its first step, the claim of its precondition
runs at the generated knowledge. -/
theorem caller_known (k : Val) : ⊢ known(callerClaim (S := S) caller k) := by
  refine Sig.known_intro_pure_step_triple fun G _ => ?_
  iintro - HK
  wp_expr_simp
  wp_apply Sig.known_wp $$ HK
  iintro %v Hv
  iexact Hv

/-- The callback is known: after its first step it returns `#42`. -/
theorem answer_known : ⊢ known(callbackClaim (S := S) answer) := by
  refine Sig.known_intro_pure_step fun G _ => ?_
  iintro -
  wp_pures
  ipureintro
  rfl

/-- The client: store `caller` in a cell it allocates, load it, and call it with the callback
`answer`. -/
def main : Exp := hl(let r := ref(#()); r ← v(&caller); (!r) v(&answer))

/-- The client returns `#42`: the claim of the function loaded from the cell runs from the known
claim of the callback, its precondition. -/
theorem main_wp : ⊢ WP main {{ v, ⌜v = hl_val(#42)⌝ }} := by
  unfold main
  wp_alloc l with Hl
  wp_pures
  wp_store
  wp_pures
  imod Sig.inv_alloc callerN (callerCell l) $$ [Hl] with #Hinv
  · iexists caller
    iframe Hl
    imodintro
    iintro %k
    iapply caller_known k
  wp_bind (!_)
  iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
  wp_load
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  ihave Hc := Hf $$ %answer
  wp_apply Sig.known_wp_triple $$ Hc [] with %v %hv
  · iapply answer_known
  ipureintro
  exact hv

/-- At every signature, from every state, no thread gets stuck and the client returns `#42`. -/
theorem main_adequate (S : Sig) (σ : State) : Adequate main σ (fun v => v = hl_val(#42)) :=
  Sig.wp_adequacy (main_wp (S := S)) σ

/-! ## The consequence on the precondition -/

/-- The consequence (`Sig.known_consequence_triple`): the known claim of the callback `answer`, as
the resource, gives the precondition of a caller at `answer`, so its claim is the claim with no
precondition of the call `f answer`. -/
theorem known_callClaim_of_answer (f : Val) :
    known(callbackClaim (S := S) answer) ⊢
      known(callerClaim f answer) -∗
        known(WP hl(v(&f) v(&answer)) {{ v, ⌜v = hl_val(#42)⌝ }}) :=
  Sig.known_consequence_triple fun G _ => by
    iintro ⟨HR, -⟩
    imodintro
    isplitl [HR]
    · iapply Sig.known_le $$ HR
    · iintro %v Hv
      imodintro
      iexact Hv

/-- A caller at `answer` returns `#42`, by its claim with no precondition (`Sig.known_wp`). -/
theorem call_answer_wp (f : Val) :
    known(callerClaim (S := S) f answer) ⊢ WP hl(v(&f) v(&answer)) {{ v, ⌜v = hl_val(#42)⌝ }} := by
  iintro Hc
  ihave Hc := known_callClaim_of_answer f $$ [] Hc
  · iapply answer_known
  wp_apply Sig.known_wp $$ Hc
  iintro %v Hv
  iexact Hv

end Examples.Interface.StoredCaller
end NoStepIndex

end
