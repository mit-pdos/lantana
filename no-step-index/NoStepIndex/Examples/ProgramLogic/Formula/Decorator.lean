import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.ProgramLogic.Formula.Replacement
import NoStepIndex.HeapLang.HeapLang

/-! # A decorator: a contract with a negative input and a returned call, moved along a policy

Replacement for codes (`NoStepIndex/ProgramLogic/Formula/Replacement.lean`) at the HeapLang world
of the formula language (`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`), on the contract
of a library function that decorates a function. The claim `input f` says that `f #()` runs, the
claim `returned g` that `g #()` returns `#42`, and the claim `decorated m f` that `m f` returns a
function `g` with the claim `returned g`, a call leaf of its postcondition. The contract of `m`
(`contract m`, with its code `contractCode m`, whose meaning is stated) is persistently, for
every `f`, the claim `input f` against the claim `decorated m f`.

**The policy.** The input is on the left of a wand and the output on its right: the contract
moves along the policy with the outputs positive and the inputs negative (`policy`,
`moves_contract`), by the rules of its constructors. No claim of the contract is in both
positions (`input_ne_decorated`: an input and an output have different postconditions). The
claim that an output returns is in neither: replacement does not walk into the postcondition of
a call leaf.

**What the moves give.** At the claims of the contract, the plain weakest precondition at what is
known (`Level.plainWp`) is the weakest precondition at what is known of the call, with the
meanings of the postcondition at what is known (`plainWp_input`, `plainWp_decorated`, from
`Encoded.plainWp_claim`): the contract at that family is `contractWp m` (`contract_plainWp`).

* Withdrawn (`withdraw_wp`, by `Level.withdraw`), the contract at what is known gives
  `contractWp m` when the input has a bridge, from its weakest precondition at what is known to
  its known claim. Deposited (`deposit_wp`, by `Level.deposit`), it is given by `contractWp m`
  when the output has a bridge.
* With what is known kept at the input (`withdraw_known_input`), it is withdrawn with no bridge
  at all: only the positive claims are replaced (`Moves.elim` at the family `outputsWp m`, chosen
  by the sign of each claim).
* The returned call is a claim in the postcondition of `decorated m f`: after the move it is
  still a known claim, in the postcondition of the weakest precondition at what is known of
  `m f` (`decoratedWp`). It is run by a second step, after the first returns (`withdraw_run`: a
  known claim runs, `Encoded.execute`, under the monotonicity of the weakest precondition).
* The function `decorate` (`λ f, λ _, f #(); #42`) satisfies the contract (`contract_decorate`):
  from the known claim of its input, the function it returns is known (`returned_known`), and so
  is the call of `decorate` (`decorated_known`).
* A client that holds the known claim of an input, from a provider of its own, runs `decorate`
  on it with weakest preconditions at what is known, the returned function included (`client`).

| Statement | Here |
|---|---|
| the claims | `input`, `returned`, `decorated` |
| the contract and its code | `contract`, `contractCode` |
| the policy: the outputs positive, the inputs negative | `policy`, `input_ne_decorated` |
| the contract moves along it | `moves_contract` |
| the weakest preconditions at what is known | `inputWp`, `decoratedWp`, `returnedWp` |
| the plain weakest preconditions at its claims | `plainWp_input`, `plainWp_decorated` |
| the contract at the plain weakest preconditions | `contractWp`, `contract_plainWp` |
| withdraw with a bridge for the input | `withdraw_wp` |
| deposit with a bridge for the output | `deposit_wp` |
| the family that replaces the outputs only | `outputsWp` |
| withdraw with the input known, with no bridge | `contractKnownInput`, `withdraw_known_input` |
| run the returned call, a second step | `contractRun`, `withdraw_run` |
| `decorate`: its returned function and its call are known | `returned_known`, `decorated_known` |
| `decorate` satisfies the contract | `contract_decorate` |
| a client with a provider of the input | `client` | -/

noncomputable section

namespace NoStepIndex
namespace FormulaWorld
namespace Decorator
open Formula
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Exp Val)
open HeapLangNotation

/-! ## The contract -/

/-- The claim of an input: the call `f #()` at the full mask, with the postcondition `True`. -/
abbrev input (f : Val) : C :=
  Encoded.claim (L := level) full hl(v(&f) #()) fun _ => Encoded.fact True

/-- The claim of a returned function: the call `g #()` returns `#42`. -/
abbrev returned (g : Val) : C :=
  Encoded.claim (L := level) full hl(v(&g) #()) fun v => Encoded.fact (v = hl_val(#42))

/-- The claim of the decorator `m` at the input `f`: the call `m f` returns a function `g` with
the claim `returned g`, a call leaf of its postcondition. -/
abbrev decorated (m f : Val) : C :=
  Encoded.claim (L := level) full hl(v(&m) v(&f)) fun g => Encoded.call (returned g)

/-- **The contract of a decorator `m`** at the knowledge `G`: persistently, for every value `f`,
the claim `input f` against the claim `decorated m f`. -/
abbrev contract (m : Val) (G : Know) : Logic :=
  iprop(□ ∀ f : Val, G (input f) -∗ G (decorated m f))

/-- **The code of the contract**: its input is a call leaf on the left of a wand, its output a
call leaf on its right. Its meaning is stated: the contract. -/
abbrev contractCode (m : Val) : Encoded level :=
  (Encoded.forallData fun f : Val =>
    (Encoded.call (input f)).wand (Encoded.call (decorated m f))).box.stated (contract m)

/-! ## The contract moves along its policy -/

/-- **The policy of the contract**: the outputs `decorated m f` are positive, the inputs
`input f` negative. -/
def policy (m : Val) : Policy C :=
  ⟨fun c => ∃ f, c = decorated m f, fun c => ∃ f, c = input f⟩

/-- **The contract moves along its policy**, by the rules of its constructors: the persistence
modality, the quantifier over values, the wand with its input along the flipped policy, and the
two call leaves where their claims are positive. -/
theorem moves_contract (m : Val) : Moves (policy m) (contractCode m).pred :=
  Encoded.moves_stated <| Encoded.moves_box <| Encoded.moves_forallData fun f =>
    Encoded.moves_wand (Encoded.moves_call ⟨f, rfl⟩) (Encoded.moves_call ⟨f, rfl⟩)

/-- **No claim of the contract is in both positions**: an input and an output differ in their
postconditions, a fact and a call leaf. -/
theorem input_ne_decorated (m f g : Val) : input f ≠ decorated m g := by
  intro h
  have h' : (Encoded.fact (L := level) True).form =
      (Encoded.call (L := level) (returned hl_val(#()))).form :=
    congrArg (fun c : C => c.post hl_val(#())) h
  cases h'

/-! ## Withdraw and deposit -/

/-- The weakest precondition at what is known of the call `f #()`. -/
abbrev inputWp (f : Val) : Logic := wp full hl(v(&f) #()) (fun _ => iprop(⌜True⌝))

/-- The weakest precondition at what is known of the call `m f`, which returns a function `g`
with the known claim `returned g`. -/
abbrev decoratedWp (m f : Val) : Logic := wp full hl(v(&m) v(&f)) (fun g => known (returned g))

/-- The weakest precondition at what is known of the call `g #()`, returning `#42`. -/
abbrev returnedWp (g : Val) : Logic :=
  wp full hl(v(&g) #()) (fun v => iprop(⌜v = hl_val(#42)⌝))

/-- **The contract at the plain weakest preconditions at what is known**: the input and the
output are weakest preconditions at what is known; the returned call is a known claim in the
postcondition of the output. -/
abbrev contractWp (m : Val) : Logic := iprop(□ ∀ f : Val, inputWp f -∗ decoratedWp m f)

/-- The plain weakest precondition at what is known of an input is `inputWp`. -/
theorem plainWp_input (f : Val) : level.plainWp (input f) = inputWp f :=
  Encoded.plainWp_claim _ _ _

/-- The plain weakest precondition at what is known of an output is `decoratedWp`: the call
leaf of its postcondition reads at what is known as the known claim. -/
theorem plainWp_decorated (m f : Val) : level.plainWp (decorated m f) = decoratedWp m f :=
  Encoded.plainWp_claim _ _ _

/-- The contract at the plain weakest preconditions at what is known is `contractWp`. -/
theorem contract_plainWp (m : Val) : contract m level.plainWp = contractWp m := by
  simp only [contract, plainWp_input, plainWp_decorated]

/-- **Withdraw the contract with a bridge for its input** (`Level.withdraw`): the contract at
what is known gives it at the plain weakest preconditions at what is known. -/
theorem withdraw_wp (m : Val) (bridge : ∀ f, inputWp f ⊢ known (input f)) :
    contract m known ⊢ contractWp m := by
  rw [← contract_plainWp]
  refine emp_sep.2.trans <| (sep_mono_left intuitionistically_emp.2).trans <|
    level.withdraw (contractCode m) (moves_contract m) fun _ ⟨f, hf⟩ => ?_
  subst hf
  rw [plainWp_input]
  exact sep_elim_right.trans (bridge f)

/-- **Deposit the contract with a bridge for its output** (`Level.deposit`): the contract at the
plain weakest preconditions at what is known gives it at what is known. The returned call needs
no bridge: it is a known claim on both sides. -/
theorem deposit_wp (m : Val) (output : ∀ f, decoratedWp m f ⊢ known (decorated m f)) :
    contractWp m ⊢ contract m known := by
  rw [← contract_plainWp]
  refine emp_sep.2.trans <| (sep_mono_left intuitionistically_emp.2).trans <|
    level.deposit (contractCode m) (moves_contract m) fun _ ⟨f, hf⟩ => ?_
  subst hf
  rw [plainWp_decorated]
  exact sep_elim_right.trans (output f)

/-! ## Withdraw with the input known -/

open Classical in
/-- The family that replaces the positive claims of the contract only: an output is its plain
weakest precondition at what is known, any other claim is what is known of it. -/
def outputsWp (m : Val) (c : C) : Logic :=
  if (policy m).pos c then level.plainWp c else known c

/-- **The contract with its input known**: the input stays a known claim, the output is its
weakest precondition at what is known, which returns a known claim. -/
abbrev contractKnownInput (m : Val) : Logic :=
  iprop(□ ∀ f : Val, known (input f) -∗ decoratedWp m f)

/-- **Withdraw the contract with its input known**, with no bridge: only the positive claims are
replaced (`Moves.elim` at `outputsWp m`). An output gives its plain weakest precondition at what
is known (`Level.run`); an input is kept, since it is not an output (`input_ne_decorated`). -/
theorem withdraw_known_input (m : Val) : contract m known ⊢ contractKnownInput m := by
  have hin : ∀ f, outputsWp m (input f) = known (input f) := fun f =>
    ite_eq_right fun ⟨g, h⟩ => input_ne_decorated m f g h
  have hout : ∀ f, outputsWp m (decorated m f) = decoratedWp m f := fun f =>
    (ite_eq_left ⟨f, rfl⟩).trans (plainWp_decorated m f)
  refine ((moves_contract m).elim (G' := outputsWp m) (fun c hc => ?_) (fun c hc => ?_)).trans ?_
  · rw [outputsWp, ite_eq_left hc]
    exact level.run c
  · obtain ⟨f, rfl⟩ := hc
    rw [hin]
  · show iprop(□ ∀ f : Val, outputsWp m (input f) -∗ outputsWp m (decorated m f)) ⊢ _
    simp only [hin, hout]
    exact .rfl

/-- **The contract with its input known and the returned call run**: the second step, after the
output returns, runs the returned function to `#42`. -/
abbrev contractRun (m : Val) : Logic :=
  iprop(□ ∀ f : Val, known (input f) -∗ wp full hl(v(&m) v(&f)) returnedWp)

/-- **Run the returned call, a second step after the move**: the returned claim is known in the
postcondition, and a known claim runs (`Encoded.execute`) under the monotonicity of the weakest
precondition. -/
theorem withdraw_run (m : Val) : contract m known ⊢ contractRun m :=
  (withdraw_known_input m).trans <| intuitionistically_mono <| forall_mono fun _ =>
    wand_mono_right <| pwp_mono fun g => Encoded.execute (L := level) full hl(v(&g) #())
      fun v => Encoded.fact (v = hl_val(#42))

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
  rw [(Encoded.fact (L := level) _).read G hG, Encoded.fact_pred]
  ipureintro
  rfl

/-- **The call of `decorate` is known** from the known claim of the input: it returns the
closure, whose call leaf reads at a global knowledge as its claim (`Encoded.read`). -/
theorem decorated_known (f : Val) : known (input f) ⊢ known (decorated decorate f) := by
  refine claims.known_intro_pure_step (S := domain) (J := ∅) (c := decorated decorate f)
    (e' := hl(λ _, v(&f) #(); #42)) (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
    fun G hG => ?_
  iintro H
  hl_pures
  hl_value
  have h : known (input f) ⊢
      level.eval G (Encoded.call (L := level) (returned (wrapped f))).form := by
    rw [(Encoded.call (L := level) (returned (wrapped f))).read G hG]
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
  have api : ⊢ contractRun decorate := contract_decorate.trans (withdraw_run _)
  iintro HR
  ihave #Hapi := api
  iapply Hapi $$ %f
  iapply provider
  iexact HR

end Decorator
end FormulaWorld
end NoStepIndex

end
