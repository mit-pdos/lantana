module

public import NoStepIndex.Tests.ProgramLogic.Formula.World
public import NoStepIndex.ProgramLogic.Formula.Replacement
public import NoStepIndex.HeapLang.Tactics

/-! # A decorator: a contract with a negative input and a returned call, moved along a polarity

Replacement at the meaning of a code: the contract of a decorator moves with the outputs positive
and the inputs negative (`moves_contract`), and not into the postcondition of an ask; withdrawn or
deposited it asks a bridge, unless its input is kept known (`withdraw_known_input`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Formula.Decorator
open NoStepIndex.Formula
open Formula.World Iris.Std.LawfulSet
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Exp Val)
open HeapLangNotation

/-! ## The contract -/

/-- The claim of an input: the claim of a task `f #()`. -/
abbrev input (f : Val) : CallClaim := task f hl_val(#())

/-- The claim of a returned function: the call `g #()` returns `#42`. -/
abbrev returned (g : Val) : CallClaim :=
  World.callClaim ⊤ hl(&g #()) fun v => Code.pure (v = hl_val(#42))

/-- The claim of `m` at `f`: `m f` returns `g` with the claim `returned g`, an ask. -/
abbrev decorated (m f : Val) : CallClaim :=
  World.callClaim ⊤ hl(&m &f) fun g => Code.call (returned g)

/-- The contract of `m` at `G`: persistently, for every `f`, `input f` against `decorated m f`. -/
abbrev contract (m : Val) (G : Know) : WProp :=
  iprop(□ ∀ f : Val, G (input f) -∗ G (decorated m f))

/-- The code of the contract, with its meaning stated. -/
abbrev contractCode (m : Val) : Code level :=
  (Code.forallData fun f : Val =>
    (Code.call (input f)).wand (Code.call (decorated m f))).box.stated (contract m)

/-! ## The contract moves along its polarity -/

/-- The polarity of the contract: the outputs `decorated m f` positive, the inputs negative. -/
def polarity (m : Val) : Polarity CallClaim :=
  ⟨fun a => ∃ f, a = decorated m f, fun a => ∃ f, a = input f⟩

theorem moves_contract (m : Val) : Moves (polarity m).inject (contractCode m).pred :=
  Moves.intuitionistically <| Moves.forall fun f =>
    Moves.wand (Moves.claim_inject (t := (polarity m).flip) ⟨f, rfl⟩)
      (Moves.claim_inject ⟨f, rfl⟩)

theorem input_ne_decorated (m f g : Val) : input f ≠ decorated m g := by
  intro h
  have h' : (Code.pure (L := level) True).form =
      (Code.call (L := level) (returned hl_val(#()))).form :=
    congrArg (fun a : CallClaim => callPost a hl_val(#())) h
  cases h'

/-! ## Withdraw and deposit -/

/-- The weakest precondition at what is known of the call `f #()`. -/
abbrev inputWp (f : Val) : WProp := wp ⊤ hl(&f #()) (fun _ => iprop(⌜True⌝))

/-- The weakest precondition of `m f`, which returns a `g` with the known claim `returned g`. -/
abbrev decoratedWp (m f : Val) : WProp :=
  wp ⊤ hl(&m &f) (fun g => World.known (returned g))

/-- The weakest precondition at what is known of the call `g #()`, returning `#42`. -/
abbrev returnedWp (g : Val) : WProp :=
  wp ⊤ hl(&g #()) (fun v => iprop(⌜v = hl_val(#42)⌝))

/-- The contract at the plain weakest preconditions at what is known. -/
abbrev contractWp (m : Val) : WProp := iprop(□ ∀ f : Val, inputWp f -∗ decoratedWp m f)

theorem plain_input (f : Val) : plain (input f) = inputWp f :=
  theory.plain_callClaim ⊤ _ fun _ => Code.pure True

theorem plain_decorated (m f : Val) : plain (decorated m f) = decoratedWp m f :=
  theory.plain_callClaim ⊤ _ fun g => Code.call (returned g)

theorem contract_plain (m : Val) :
    contract m World.plainKnown = contractWp m := by
  simp only [contract, Theory.plainKnown_inject, plain_input, plain_decorated]

theorem withdraw_wp (m : Val) (bridge : ∀ f, inputWp f ⊢ World.known (input f)) :
    contract m World.known ⊢ contractWp m := by
  rw [← contract_plain]
  refine theory.withdraw_inject (moves_contract m) fun _ ⟨f, hf⟩ => ?_
  subst hf
  simp only [plain_input]
  exact bridge f

/-- The returned call needs no bridge: it is a known claim on both sides. -/
theorem deposit_wp (m : Val)
    (output : ∀ f, decoratedWp m f ⊢ World.known (decorated m f)) :
    contractWp m ⊢ contract m World.known := by
  rw [← contract_plain]
  refine theory.deposit_inject (moves_contract m) fun _ ⟨f, hf⟩ => ?_
  subst hf
  simp only [plain_decorated]
  exact output f

/-! ## Withdraw with the input known -/

open Classical in
/-- The call claims that withdraw the positive claims of the contract only: an output is its plain
weakest precondition at what is known, any other call claim is what is known of it. -/
def outputsWp (m : Val) (a : CallClaim) : WProp :=
  if (polarity m).pos a then plain a else World.known a

/-- The contract with its input known: the output is its weakest precondition at what is known. -/
abbrev contractKnownInput (m : Val) : WProp :=
  iprop(□ ∀ f : Val, World.known (input f) -∗ decoratedWp m f)

theorem withdraw_known_input (m : Val) : contract m World.known ⊢ contractKnownInput m := by
  have hin : ∀ f, outputsWp m (input f) = World.known (input f) := fun f =>
    ite_eq_right fun ⟨g, h⟩ => input_ne_decorated m f g h
  have hout : ∀ f, outputsWp m (decorated m f) = decoratedWp m f := fun f =>
    (ite_eq_left ⟨f, rfl⟩).trans (plain_decorated m f)
  refine ((moves_contract m).to_replaceLocal (H := outputsWp m) (fun a ha => ?_)
    (fun a ha => ?_)).trans ?_
  · rw [outputsWp, ite_eq_left (Polarity.inject_pos.1 ha)]
    exact theory.known_plain a
  · obtain ⟨f, rfl⟩ := Polarity.inject_neg.1 ha
    rw [hin]
  · simp only [contract, replaceLocal_inject, hin, hout]
    exact .rfl

/-- The contract with its input known and the returned call run to `#42`. -/
abbrev contractRun (m : Val) : WProp :=
  iprop(□ ∀ f : Val, World.known (input f) -∗ wp ⊤ hl(&m &f) returnedWp)

theorem withdraw_run (m : Val) : contract m World.known ⊢ contractRun m :=
  (withdraw_known_input m).trans <| intuitionistically_mono <| forall_mono fun _ =>
    wand_mono_right <| pwp_mono fun g =>
      theory.known_wp ⊤ hl(&g #()) fun v => Code.pure (v = hl_val(#42))

/-! ## A decorator that satisfies the contract -/

/-- The decorator: it returns a one-use closure that calls its input once and returns `#42`. -/
def decorate : Val := hl_val(λ f, λ _, f #(); #42)

/-- The closure that `decorate f` returns. -/
abbrev wrapped (f : Val) : Val := hl_val(λ _, &f #(); #42)

theorem returned_known (f : Val) :
    World.known (input f) ⊢ World.known (returned (wrapped f)) := by
  refine theory.known_intro_pure_step (e' := hl(&f #(); #42))
    purePrimStep_beta fun G hG => ?_
  iintro Hf
  wp_bind
  iapply pwp_of_callClaim_wand (p := fun _ => Code.pure True) subset_refl rfl
  isplitl [Hf]
  · iapply hG.known_le $$ Hf
  iintro %v -
  wp_pures
  ipureintro
  rfl

theorem decorated_known (f : Val) :
    World.known (input f) ⊢ World.known (decorated decorate f) := by
  refine theory.known_intro_pure_step (e' := hl(λ _, &f #(); #42))
    purePrimStep_beta fun G hG => ?_
  iintro H
  wp_pures
  iapply (returned_known f).trans (hG.known_le _) $$ H

theorem contract_decorate : ⊢ contract decorate World.known := by
  imodintro
  iintro %f Hf
  iapply decorated_known f $$ Hf

/-- A client runs `decorate` from the local proof of a provider of its input, with no bridge. -/
theorem decorate_client (f : Val) (R : WProp) (provider : R ⊢ World.known (input f)) :
    R ⊢ wp ⊤ hl(&decorate &f) returnedWp := by
  have api : ⊢ contractRun decorate := contract_decorate.trans (withdraw_run _)
  iintro HR
  ihave #Hapi := api
  iapply Hapi $$ %f
  iapply provider $$ HR

end Tests.ProgramLogic.Formula.Decorator
end NoStepIndex

end
