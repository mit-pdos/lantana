import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.HeapLang.HeapLang
import NoStepIndex.HeapLang.Adequacy

/-! # A claim in the postcondition of a claim

A postcondition may contain another claim, as a call leaf, at the HeapLang world of the formula
language (`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`). The function `returner`
returns the function `ret42`, which returns `#42`. The claim `inner f` says that `f #()` returns
`#42`; the claim `outer` says that `returner #()` returns a value `f` with the claim `inner f`,
written as a call leaf in its postcondition. No new connective, no depth of nesting and no
representation of postconditions is chosen: the postcondition is a formula, and a call leaf is
one of its leaves.

* `inner ret42` is known after one pure step (`inner_known`). `outer` is known after one pure
  step too (`outer_known`): its postcondition at a global knowledge `G` is the call leaf of
  `inner ret42` read at `G`, which is the claim itself (`Level.read_call`), and `G` contains what
  is known (`Claims.Global.le`).
* At what is known, the call leaf reads as the known claim, so `outer` runs with the known claim
  `inner f` as its postcondition (`outer_run`), and the program `(returner #()) #()` returns `#42`
  (`twice_wp`, `twice_result`).
* **Consequence at known claims** (`consequence`): a known claim gives the known claim about the
  same expression at the same mask with a postcondition that is weaker at every global knowledge.
  The target claim is introduced at each global knowledge from the validity of the source at that
  knowledge; no fact is moved from one claim to another.

| Statement | Here |
|---|---|
| a known claim gives one with a weaker postcondition | `consequence` |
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

/-- **Consequence at known claims.** A known claim gives the known claim about the same
expression at the same mask whose postcondition is weaker at every global knowledge. -/
theorem consequence (E : Mask) (e : Exp) (Q R : Val → F)
    (h : ∀ G, Global G → ∀ v, L.eval G (Q v) ⊢ L.eval G (R v)) :
    K ⟨E, e, Q⟩ ⊢ K ⟨E, e, R⟩ := by
  refine Claims.known_intro (A := claims) fun G hG =>
    (Claims.Global.known_valid (A := claims) hG ⟨E, e, Q⟩).trans ?_
  unfold Claims.valid
  refine fupd_mono ?_
  exact wpPre_mono_world_post (fun _ _ _ => .rfl) (NSet.Subset.refl _)
    (h G hG) (fun _ => pwp_mono (h G hG)) (fun _ _ => .rfl)

/-- The function that returns `#42`. -/
def ret42 : Val := hl_val(λ _, #42)

/-- The function that returns `ret42`. -/
def returner : Val := hl_val(λ _, v(&ret42))

/-- The postcondition "the value is `#42`". -/
abbrev answer (v : Val) : F := .fact (v = hl_val(#42))

/-- The claim of a function that returns `#42`. -/
abbrev inner (f : Val) : C := ⟨full, hl(v(&f) #()), answer⟩

/-- The claim of `returner`: it returns a function `f` with the claim `inner f`, a call leaf of
its postcondition. -/
abbrev outer : C := ⟨full, hl(v(&returner) #()), fun f => .call full hl(v(&f) #()) answer⟩

/-- `inner ret42` is known after one pure step. -/
theorem inner_known : ⊢ K (inner ret42) := by
  refine claims.known_intro_pure_step (S := domain) (J := ∅) (c := inner ret42)
    (e' := hl(#42)) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G hG => ?_
  exact (pure_intro rfl).trans
    (gwp_value (v := hl_val(#42)) (Φ := fun v => iprop(⌜v = hl_val(#42)⌝)))

/-- **`outer` is known** after one pure step: at a global knowledge, the call leaf of its
postcondition is the claim `inner ret42`, which contains what is known of it. -/
theorem outer_known : ⊢ K outer := by
  refine claims.known_intro_pure_step (S := domain) (J := ∅) (c := outer)
    (e' := hl(v(&ret42))) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun G hG => ?_
  refine Entails.trans ?_ (gwp_value (v := ret42) (Φ := claims.post G outer))
  change _ ⊢ L.eval G (.call (inner ret42).mask (inner ret42).expr (inner ret42).post)
  rw [L.read_call hG (inner ret42)]
  exact inner_known.trans (Claims.Global.le (A := claims) hG (inner ret42))

/-- **`outer` returns a value with a known claim**: at what is known, the call leaf of its
postcondition reads as the known claim. -/
theorem outer_run : ⊢ wp full hl(v(&returner) #()) (fun f => K (inner f)) := by
  have h : (fun v => L.eval K (outer.post v)) = (fun f => K (inner f)) :=
    funext fun v => L.read_call L.global_known (inner v)
  rw [← h]
  exact outer_known.trans (L.run outer)

/-- Call `returner`, then the function that it returns. -/
def twice : Exp := hl((v(&returner) #()) #())

/-- `(returner #()) #()` returns `#42`, as a weakest precondition at what is known. -/
theorem twice_wp : ⊢ wp full twice (fun v => iprop(⌜v = hl_val(#42)⌝)) := by
  show ⊢ pwp domain (claims.dec K) ∅ ⊥ domain twice _
  unfold twice
  hl_bind
  iapply gwp_wand
  isplitl []
  · iapply outer_run
  iintro %f Hf
  have step : K (inner f) ⊢ pwp domain (claims.dec K) ∅ ⊥ domain hl(v(&f) #())
      (fun v => iprop(⌜v = hl_val(#42)⌝)) := L.run (inner f)
  iapply step
  iexact Hf

/-- **From the empty heap, no thread gets stuck, and the main thread returns `#42`.** -/
theorem twice_result (es : List Exp) (σ : State)
    (hsteps : ([twice], (default : State)) -·->ₜₚ* (es, σ)) :
    (∀ t ∈ es, NotStuck (t, σ)) ∧ ∀ v, es.head? = some (ofVal v) → v = hl_val(#42) :=
  pwp_adequacy_heap (S := domain) (d := claims.dec K)
    (φ := fun v => v = hl_val(#42)) twice_wp es σ hsteps

end Nested
end FormulaWorld
end NoStepIndex

end
