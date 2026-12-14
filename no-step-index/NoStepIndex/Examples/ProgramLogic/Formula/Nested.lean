import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

/-! # A claim in the postcondition of a claim

A postcondition may contain another claim, as a call leaf, at the HeapLang world of the formula
language (`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`). The function `returner`
returns the function `ret42`, which returns `#42`. The claim `inner f` says that `f #()` returns
`#42`, a fact (`answer`); the claim `outer` says that `returner #()` returns a value `f` with the
claim `inner f`, a call leaf (`Encoded.call`) in its postcondition. Both are claims of families
of codes (`Encoded.claim`). No new connective, no depth of nesting and no representation of
postconditions is chosen: the postcondition is a family of codes, and a call leaf is one of
them.

* `inner ret42` is known after one pure step (`inner_known`): its postcondition at a global
  knowledge reads as the fact (`Encoded.read`). `outer` is known after one pure step too
  (`outer_known`): its postcondition at a global knowledge `G` is the call leaf of `inner ret42`
  read at `G`, which is the claim itself (`Level.read_call`), and `G` contains what is known
  (`Claims.Global.le`).
* At what is known, the call leaf reads as the known claim, so `outer` runs with the known claim
  `inner f` as its postcondition (`outer_run`, `Encoded.execute`). That claim is run by a second
  step, after the first returns, and the program `(returner #()) #()` returns `#42` (`twice_wp`,
  `twice_result`). This is how replacement treats a claim in a postcondition
  (`NoStepIndex/ProgramLogic/Formula/Replacement.lean`): the claim that returns it is replaced as
  a whole, and the returned claim is replaced after the run.
* A postcondition with a call leaf is weakened at every global knowledge, where the call leaf
  reads as the claim of that knowledge, and not at what is known alone: the rule of consequence
  of known claims (`Claims.known_consequence`,
  `NoStepIndex/ProgramLogic/Knowledge/Positions.lean`) introduces the target claim at each global
  knowledge from the validity of the source there, and moves no fact from one claim to another.

| Statement | Here |
|---|---|
| the postcondition `#42`, the claims | `answer`, `inner`, `outer` |
| `inner ret42` and `outer` are known | `inner_known`, `outer_known` |
| `outer` returns a value with a known claim | `outer_run` |
| `(returner #()) #()` returns `#42`, from the empty heap | `twice_wp`, `twice_result` | -/

noncomputable section

namespace NoStepIndex
namespace FormulaWorld
namespace Nested
open Formula
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- The function that returns `#42`. -/
def ret42 : Val := hl_val(λ _, #42)

/-- The function that returns `ret42`. -/
def returner : Val := hl_val(λ _, v(&ret42))

/-- The postcondition "the value is `#42`", as a code. -/
abbrev answer (v : Val) : Encoded level := Encoded.fact (v = hl_val(#42))

/-- The claim of a function that returns `#42`. -/
abbrev inner (f : Val) : C := Encoded.claim (L := level) full hl(v(&f) #()) answer

/-- The claim of `returner`: it returns a function `f` with the claim `inner f`, a call leaf of
its postcondition. -/
abbrev outer : C :=
  Encoded.claim (L := level) full hl(v(&returner) #()) fun f => Encoded.call (inner f)

/-- `inner ret42` is known after one pure step. -/
theorem inner_known : ⊢ known (inner ret42) := by
  refine claims.known_intro_pure_step (S := domain) (J := ∅) (c := inner ret42)
    (e' := hl(#42)) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G hG => ?_
  refine Entails.trans ?_ (gwp_value (v := hl_val(#42)) (Φ := claims.post G (inner ret42)))
  change _ ⊢ level.eval G (answer hl_val(#42)).form
  rw [(answer hl_val(#42)).read G hG]
  exact pure_intro rfl

/-- **`outer` is known** after one pure step: at a global knowledge, the call leaf of its
postcondition is the claim `inner ret42`, which contains what is known of it. -/
theorem outer_known : ⊢ known outer := by
  refine claims.known_intro_pure_step (S := domain) (J := ∅) (c := outer)
    (e' := hl(v(&ret42))) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun G hG => ?_
  refine Entails.trans ?_ (gwp_value (v := ret42) (Φ := claims.post G outer))
  change _ ⊢ level.eval G (Encoded.call (L := level) (inner ret42)).form
  rw [(Encoded.call (L := level) (inner ret42)).read G hG]
  exact inner_known.trans (Claims.Global.le (A := claims) hG (inner ret42))

/-- **`outer` returns a value with a known claim**: at what is known, the call leaf of its
postcondition reads as the known claim (`Encoded.execute`). -/
theorem outer_run : ⊢ wp full hl(v(&returner) #()) (fun f => known (inner f)) :=
  outer_known.trans (Encoded.execute _ _ _)

/-- Call `returner`, then the function that it returns. -/
def twice : Exp := hl((v(&returner) #()) #())

/-- `(returner #()) #()` returns `#42`, as a weakest precondition at what is known. -/
theorem twice_wp : ⊢ wp full twice (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  show ⊢ pwp domain (claims.dec known) ∅ ⊥ domain twice _
  unfold twice
  hl_bind
  iapply gwp_wand
  isplitl []
  · iapply outer_run
  iintro %f Hf
  have step : known (inner f) ⊢ pwp domain (claims.dec known) ∅ ⊥ domain hl(v(&f) #())
      (fun v => iprop(⌜v = hl_val(#42)⌝)) := Encoded.execute _ _ _
  iapply step
  iexact Hf

/-- **From the empty heap, no thread gets stuck, and the main thread returns `#42`.** -/
theorem twice_result (es : List Exp) (σ : State)
    (hsteps : ([twice], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ t ∈ es, NotStuck (t, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#42) :=
  pwp_adequacy_heap (S := domain) (d := claims.dec known)
    (φ := fun v => v = hl_val(#42)) twice_wp es σ hsteps

end Nested
end FormulaWorld
end NoStepIndex

end
