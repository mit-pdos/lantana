import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.ProgramLogic.Formula.Replacement
import NoStepIndex.HeapLang.Tactics

/-! # A decorator: a contract with a negative input and a returned call, moved along a polarity

Replacement (`docs/two-foundations.md` §5, "Positions and replacement") at the meaning of a code,
at the world of `Examples/ProgramLogic/Formula/World.lean`. The contract of a decorator `m` is,
persistently for every `f`, the claim of a task `f #()` against the claim that `m f` returns a
function with a claim of its own, a call leaf of the postcondition. It moves along the polarity
with the outputs positive and the inputs negative (`moves_contract`); replacement does not walk
into the postcondition of a call leaf. Withdrawn or deposited, it asks for a bridge at the input or
the output (`withdraw_wp`, `deposit_wp`); with the input kept known, only the call claims of the
outputs are replaced and it is withdrawn with no bridge (`withdraw_known_input`), and the returned
call runs in a second step (`withdraw_run`). The decorator `decorate` satisfies the contract
(`contract_decorate`), and a client with a provider of its input runs it (`client`). -/

noncomputable section

namespace NoStepIndex
namespace Formula.Decorator
open Formula.World
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Exp Val)
open HeapLangNotation

/-! ## The contract -/

/-- The claim of an input: the claim of a task `f #()`. -/
abbrev input (f : Val) : C := task f hl_val(#())

/-- The claim of a returned function: the call `g #()` returns `#42`. -/
abbrev returned (g : Val) : C :=
  Encoded.claim (L := level) full hl(v(&g) #()) fun v => Encoded.fact (v = hl_val(#42))

/-- The claim of the decorator `m` at the input `f`: the call `m f` returns a function `g` with
the claim `returned g`, a call leaf of its postcondition. -/
abbrev decorated (m f : Val) : C :=
  Encoded.claim (L := level) full hl(v(&m) v(&f)) fun g => Encoded.call (returned g)

/-- The contract of a decorator `m` at the knowledge `G`: persistently, for every value `f`, the
claim `input f` against the claim `decorated m f`. -/
abbrev contract (m : Val) (G : Know) : Logic :=
  iprop(□ ∀ f : Val, G (Claim.inject (input f)) -∗ G (Claim.inject (decorated m f)))

/-- The code of the contract: its input is a call leaf on the left of a wand, its output a call
leaf on its right. Its meaning is stated. -/
abbrev contractCode (m : Val) : Encoded level :=
  (Encoded.forallData fun f : Val =>
    (Encoded.call (input f)).wand (Encoded.call (decorated m f))).box.stated (contract m)

/-! ## The contract moves along its polarity -/

/-- The polarity of the contract: the outputs `decorated m f` are positive, the inputs `input f`
negative. -/
def polarity (m : Val) : Polarity Key :=
  ⟨fun k => ∃ f, k = Claim.inject (decorated m f), fun k => ∃ f, k = Claim.inject (input f)⟩

theorem moves_contract (m : Val) : Moves (polarity m) (contractCode m).pred :=
  Moves.intuitionistically <| Moves.forall fun f =>
    Moves.wand (Moves.claim ⟨f, rfl⟩) (Moves.claim ⟨f, rfl⟩)

/-- No claim of the contract is in both positions: the injection is injective, and an input and
an output differ in their postconditions, a fact and a call leaf. -/
theorem input_ne_decorated (m f g : Val) :
    (Claim.inject (input f) : Key) ≠ Claim.inject (decorated m g) := by
  intro h
  have h' : (Encoded.fact (L := level) True).form =
      (Encoded.call (L := level) (returned hl_val(#()))).form :=
    congrArg (fun a : C => callPost a hl_val(#())) (Claim.inject_injective h)
  cases h'

/-! ## Withdraw and deposit -/

/-- The weakest precondition at what is known of the call `f #()`. -/
abbrev inputWp (f : Val) : Logic := wp full hl(v(&f) #()) (fun _ => iprop(⌜True⌝))

/-- The weakest precondition at what is known of the call `m f`, which returns a function `g`
with the known claim `returned g`. -/
abbrev decoratedWp (m f : Val) : Logic :=
  wp full hl(v(&m) v(&f)) (fun g => World.known (Claim.inject (returned g)))

/-- The weakest precondition at what is known of the call `g #()`, returning `#42`. -/
abbrev returnedWp (g : Val) : Logic :=
  wp full hl(v(&g) #()) (fun v => iprop(⌜v = hl_val(#42)⌝))

/-- The contract at the plain weakest preconditions at what is known: the returned call is a
known claim in the postcondition of the output. -/
abbrev contractWp (m : Val) : Logic := iprop(□ ∀ f : Val, inputWp f -∗ decoratedWp m f)

theorem plainWp_input (f : Val) : plain (input f) = inputWp f :=
  congrArg (wp full _) (funext fun _ => (Encoded.fact (L := level) True).read World.known)

theorem plainWp_decorated (m f : Val) : plain (decorated m f) = decoratedWp m f :=
  congrArg (wp full _) (funext fun g => (Encoded.call (L := level) (returned g)).read World.known)

theorem contract_plainWp (m : Val) :
    contract m (theory.plainKnown (Expr := Exp) masks ∅) = contractWp m := by
  simp only [contract, Theory.plainKnown_call, plainWp_input, plainWp_decorated]

theorem withdraw_wp (m : Val) (bridge : ∀ f, inputWp f ⊢ World.known (Claim.inject (input f))) :
    contract m World.known ⊢ contractWp m := by
  rw [← contract_plainWp]
  refine theory.withdraw masks ∅ (moves_contract m) fun _ ⟨f, hf⟩ => ?_
  obtain rfl := Claim.inject_injective hf
  simp only [plainWp_input]
  exact bridge f

/-- Deposit the contract with a bridge for its output (`Theory.deposit`). The returned call needs
no bridge: it is a known claim on both sides. -/
theorem deposit_wp (m : Val)
    (output : ∀ f, decoratedWp m f ⊢ World.known (Claim.inject (decorated m f))) :
    contractWp m ⊢ contract m World.known := by
  rw [← contract_plainWp]
  refine theory.deposit masks ∅ (moves_contract m) fun _ ⟨f, hf⟩ => ?_
  obtain rfl := Claim.inject_injective hf
  simp only [plainWp_decorated]
  exact output f

/-! ## Withdraw with the input known -/

open Classical in
/-- The call claims that withdraw the positive claims of the contract only: an output is its plain
weakest precondition at what is known, any other call claim is what is known of it. -/
def outputsWp (m : Val) (a : C) : Logic :=
  if (polarity m).pos (Claim.inject a) then plain a else World.known (Claim.inject a)

/-- The contract with its input known: the output is its weakest precondition at what is known,
which returns a known claim. -/
abbrev contractKnownInput (m : Val) : Logic :=
  iprop(□ ∀ f : Val, World.known (Claim.inject (input f)) -∗ decoratedWp m f)

/-- Withdraw the contract with its input known, with no bridge: only the call claims of the
outputs are replaced (`Moves.to_replaceLocal` at `outputsWp m`). -/
theorem withdraw_known_input (m : Val) : contract m World.known ⊢ contractKnownInput m := by
  have hin : ∀ f, outputsWp m (input f) = World.known (Claim.inject (input f)) := fun f =>
    ite_eq_right fun ⟨g, h⟩ => input_ne_decorated m f g h
  have hout : ∀ f, outputsWp m (decorated m f) = decoratedWp m f := fun f =>
    (ite_eq_left ⟨f, rfl⟩).trans (plainWp_decorated m f)
  refine ((moves_contract m).to_replaceLocal (X := outputsWp m) (fun a ha => ?_)
    (fun a ha => ?_)).trans ?_
  · rw [outputsWp, ite_eq_left ha]
    exact theory.run masks ∅ a
  · obtain ⟨f, hf⟩ := ha
    obtain rfl := Claim.inject_injective hf
    rw [hin]
  · simp only [contract, replaceLocal_inject, hin, hout]
    exact .rfl

/-- The contract with its input known and the returned call run to `#42`. -/
abbrev contractRun (m : Val) : Logic :=
  iprop(□ ∀ f : Val, World.known (Claim.inject (input f)) -∗ wp full hl(v(&m) v(&f)) returnedWp)

theorem withdraw_run (m : Val) : contract m World.known ⊢ contractRun m :=
  (withdraw_known_input m).trans <| intuitionistically_mono <| forall_mono fun _ =>
    wand_mono_right <| pwp_mono fun g => Encoded.execute (T := theory) (masks := masks) (J := ∅)
      full hl(v(&g) #()) fun v => Encoded.fact (v = hl_val(#42))

/-! ## A decorator that satisfies the contract -/

/-- The decorator: it returns a one-use closure that calls its input once and returns `#42`. -/
def decorate : Val := hl_val(λ f, λ _, f #(); #42)

/-- The closure that `decorate f` returns. -/
abbrev wrapped (f : Val) : Val := hl_val(λ _, v(&f) #(); #42)

theorem returned_known (f : Val) :
    World.known (Claim.inject (input f)) ⊢ World.known (Claim.inject (returned (wrapped f))) := by
  refine theory.known_intro_pure_step masks ∅ (e' := hl(v(&f) #(); #42))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G hG => ?_
  iintro Hf
  hl_bind
  iapply pwp_wand (Φ := fun _ => (Encoded.fact (L := level) True).pred G)
  isplitl [Hf]
  · iapply pwp_of_claim (L := level) masks ∅ (G := G) (E := full)
      (p := fun _ => Encoded.fact True) rfl
    have hi : World.known (Claim.inject (input f)) ⊢ G (Claim.inject (input f)) :=
      hG.known_le _
    iapply hi
    iexact Hf
  iintro %v -
  hl_pures
  hl_value
  rw [Encoded.fact_pred]
  ipureintro
  rfl

theorem decorated_known (f : Val) :
    World.known (Claim.inject (input f)) ⊢ World.known (Claim.inject (decorated decorate f)) := by
  refine theory.known_intro_pure_step masks ∅ (e' := hl(λ _, v(&f) #(); #42))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G hG => ?_
  iintro H
  hl_pures
  hl_value
  have h : World.known (Claim.inject (input f)) ⊢ G (Claim.inject (returned (wrapped f))) :=
    (returned_known f).trans (hG.known_le _)
  rw [Encoded.call_pred]
  iapply h
  iexact H

theorem contract_decorate : ⊢ contract decorate World.known := by
  imodintro
  iintro %f Hf
  iapply decorated_known f
  iexact Hf

/-- A client with a provider of its input runs `decorate` on it, the returned function included:
only the local proof of the provider is needed, no bridge. -/
theorem client (f : Val) (R : Logic) (provider : R ⊢ World.known (Claim.inject (input f))) :
    R ⊢ wp full hl(v(&decorate) v(&f)) returnedWp := by
  have api : ⊢ contractRun decorate := contract_decorate.trans (withdraw_run _)
  iintro HR
  ihave #Hapi := api
  iapply Hapi $$ %f
  iapply provider
  iexact HR

end Formula.Decorator
end NoStepIndex

end
