import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.ProgramLogic.Formula.Variance
import NoStepIndex.HeapLang.HeapLang

/-! # A decorator: the views of a contract with a negative input and a returned call

The views of a formula (`NoStepIndex/ProgramLogic/Formula/Variance.lean`) at the HeapLang world of
the formula language (`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`), on the contract of
a library function that decorates a function. The claim `input f` says that `f #()` runs, the
claim `returned g` that `g #()` returns `#42`, and the claim `decorated m f` that `m f` returns a
function `g` with the claim `returned g`, a call leaf of its postcondition. The contract of `m`
(`contract m`, with its code `contractCode m`) is persistently, for every `f`, the claim
`input f` against the claim `decorated m f`. Its input is a call in a negative position; its
output, and the call that the output returns, are in positive positions.

**The views.** With every call as its weakest precondition at what is known, the contract is
`contractWp m`: the same in both directions (`Level.direction_independent`), and computed by the
traversal (`wpView_contract`). With what is known as the requirement of its input
(`Strategy.adapt`), the outward view `contractKnownInput m` keeps the input a known claim while
the output and the returned call run (`adaptView_contract`).

**What they give.**
* Taken out (`withdraw_wp`), the contract gives its view by weakest preconditions when the input
  has a bridge (`Level.Bridge`); put in (`deposit_wp`), it needs the bridges of the other
  direction, those of the output and of the call it returns.
* With what is known as the requirement of the input (`withdraw_known_input`), it gives its
  outward view with no bridge at all (`Level.bounds`).
* The function `decorate` (`λ f, λ _, f #(); #42`) satisfies the contract (`contract_decorate`):
  from the known claim of its input, the function it returns is known
  (`returned_known`), and so is the call of `decorate` (`decorated_known`).
* A client that holds the known claim of an input, from a provider of its own, runs `decorate`
  on it with weakest preconditions at what is known, the returned function included (`client`).

The theorems are stated on the proposition that the code of the contract means at what is known:
the traversal walks the formula of the code, and the code reads it back
(`Encoded.read_known`).

| Statement | Here |
|---|---|
| the claims | `input`, `returned`, `decorated` |
| the contract and its code | `contract`, `contractCode` |
| the view by weakest preconditions, computed | `contractWp`, `wpView_contract` |
| the outward view with a known input, computed | `contractKnownInput`, `adaptView_contract` |
| withdraw with a bridge for the input; deposit with the others | `withdraw_wp`, `deposit_wp` |
| withdraw with the input known, with no bridge | `withdraw_known_input` |
| `decorate`: its returned function and its call are known | `returned_known`, `decorated_known` |
| `decorate` satisfies the contract | `contract_decorate` |
| a client with a provider of the input | `client` | -/

noncomputable section

namespace NoStepIndex
namespace FormulaWorld
namespace Decorator
open Formula Direction
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Exp Val)
open HeapLangNotation

/-! ## The contract -/

/-- The claim of an input: the call `f #()` at the full mask, with the postcondition `True`. -/
abbrev input (f : Val) : C := ⟨full, hl(v(&f) #()), fun _ => .fact True⟩

/-- The claim of a returned function: the call `g #()` returns `#42`. -/
abbrev returned (g : Val) : C := ⟨full, hl(v(&g) #()), fun v => .fact (v = hl_val(#42))⟩

/-- The claim of the decorator `m` at the input `f`: the call `m f` returns a function `g` with
the claim `returned g`, a call leaf of its postcondition. -/
abbrev decorated (m f : Val) : C :=
  ⟨full, hl(v(&m) v(&f)), fun g => .call (returned g).mask (returned g).expr (returned g).post⟩

/-- **The contract of a decorator `m`** at the knowledge `G`: persistently, for every value `f`,
the claim `input f` against the claim `decorated m f`. -/
abbrev contract (m : Val) (G : Know) : Logic :=
  iprop(□ ∀ f : Val, G (input f) -∗ G (decorated m f))

/-- **The code of the contract**: its input is a call leaf in a negative position, its output a
call leaf in a positive one. -/
def contractCode (m : Val) : Encoded level (contract m) :=
  Encoded.box (Encoded.forall Ty.val (P := fun f G => iprop(G (input f) -∗ G (decorated m f)))
    fun f => (Encoded.call (input f)).wand (Encoded.call (decorated m f)))

/-! ## Its views -/

/-- The weakest precondition at what is known of the call `f #()`. -/
abbrev inputWp (f : Val) : Logic := wp full hl(v(&f) #()) (fun _ => iprop(⌜True⌝))

/-- The weakest precondition at what is known of the call `g #()`, returning `#42`. -/
abbrev returnedWp (g : Val) : Logic := wp full hl(v(&g) #()) (fun v => iprop(⌜v = hl_val(#42)⌝))

/-- **The view by weakest preconditions** of the contract: every call, the returned one
included, is its weakest precondition at what is known. -/
abbrev contractWp (m : Val) : Logic :=
  iprop(□ ∀ f : Val, inputWp f -∗ wp full hl(v(&m) v(&f)) returnedWp)

/-- **The outward view with a known input**: the input stays a known claim, the output and the
returned call are weakest preconditions at what is known. -/
abbrev contractKnownInput (m : Val) : Logic :=
  iprop(□ ∀ f : Val, known (input f) -∗ wp full hl(v(&m) v(&f)) returnedWp)

/-- The view by weakest preconditions of the formula of the contract is `contractWp`, by
computation. -/
theorem wpView_contract (m : Val) : level.wpView (contractCode m).form = contractWp m := rfl

/-- The outward view of the formula of the contract, with what is known as the requirement of its
input, is `contractKnownInput`, by computation. -/
theorem adaptView_contract (m : Val) :
    (Strategy.adapt (L := level) known fun _ => .rfl).view out (contractCode m).form =
      contractKnownInput m := rfl

/-! ## What the views give -/

/-- **Withdraw the contract with a bridge for its input**: the contract at what is known gives
its view by weakest preconditions. -/
theorem withdraw_wp (m : Val) (bridge : ∀ f, level.Bridge (input f)) :
    contract m known ⊢ contractWp m :=
  (contractCode m).read_known ▸ level.withdraw (contractCode m).form fun f =>
    ⟨⟨bridge f, fun _ => trivial⟩, trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩

/-- **Deposit the contract with bridges in the other direction**: the view by weakest
preconditions gives the contract when its output, and the call that it returns, have bridges. -/
theorem deposit_wp (m : Val) (output : ∀ f, level.Bridge (decorated m f))
    (ret : ∀ g, level.Bridge (returned g)) :
    contractWp m ⊢ contract m known :=
  (contractCode m).read_known ▸ level.deposit (contractCode m).form fun f =>
    ⟨⟨trivial, fun _ => trivial⟩, output f, fun g => ⟨ret g, fun _ => trivial⟩⟩

/-- **Withdraw the contract with its input known**, with no bridge: the output and the returned
call are weakest preconditions at what is known (`Level.bounds`). -/
theorem withdraw_known_input (m : Val) : contract m known ⊢ contractKnownInput m :=
  (contractCode m).read_known ▸ (level.bounds known (fun _ => .rfl) (contractCode m).form).2

/-! ## A decorator that satisfies the contract -/

/-- The decorator: it returns a one-use closure that calls its input once and returns `#42`. -/
def decorate : Val := hl_val(λ f, λ _, f #(); #42)

/-- The closure that `decorate f` returns. -/
abbrev wrapped (f : Val) : Val := hl_val(λ _, v(&f) #(); #42)

/-- **The returned function is known** from the known claim of the input: it runs the input,
through the licence of the knowledge, and returns `#42`. -/
theorem returned_known (f : Val) : known (input f) ⊢ known (returned (wrapped f)) := by
  refine claims.known_intro_pure_step (S := domain) (J := ∅) (c := returned (wrapped f))
    (e' := hl(v(&f) #(); #42)) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun G hG => ?_
  iintro Hf
  hl_bind
  iapply pwp_wand (Φ := claims.post G (input f))
  isplitl [Hf]
  · iapply Claims.pwp_of_claim (A := claims) (S := domain) (J := ∅) (G := G) (c := input f) rfl
    have hi : known (input f) ⊢ G (input f) := Claims.Global.le (A := claims) hG (input f)
    iapply hi
    iexact Hf
  iintro %v -
  hl_pures
  hl_value
  isimp only [Level.eval]
  ipureintro
  trivial

/-- **The call of `decorate` is known** from the known claim of the input: it returns the
closure, whose call leaf reads at a global knowledge as its claim (`Level.read_call`). -/
theorem decorated_known (f : Val) : known (input f) ⊢ known (decorated decorate f) := by
  refine claims.known_intro_pure_step (S := domain) (J := ∅) (c := decorated decorate f)
    (e' := hl(λ _, v(&f) #(); #42)) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun G hG => ?_
  iintro H
  hl_pures
  hl_value
  have h : known (input f) ⊢
      level.eval G (.call (returned (wrapped f)).mask (returned (wrapped f)).expr
        (returned (wrapped f)).post) := by
    rw [level.read_call hG (returned (wrapped f))]
    exact (returned_known f).trans (Claims.Global.le (A := claims) hG _)
  iapply h
  iexact H

/-- **`decorate` satisfies the contract**, at what is known. -/
theorem contract_decorate : ⊢ contract decorate known := by
  imodintro
  iintro %f Hf
  iapply decorated_known f
  iexact Hf

/-- **A client with a provider of its input**: from anything that gives the known claim of the
input, `decorate` runs on it, as a weakest precondition at what is known, the returned function
included. Only the local proof of the provider is needed: no bridge. -/
theorem client (f : Val) (R : Logic) (provider : R ⊢ known (input f)) :
    R ⊢ wp full hl(v(&decorate) v(&f)) returnedWp := by
  have api : ⊢ contractKnownInput decorate := contract_decorate.trans (withdraw_known_input _)
  iintro HR
  ihave #Hapi := api
  iapply Hapi $$ %f
  iapply provider
  iexact HR

end Decorator
end FormulaWorld
end NoStepIndex

end
