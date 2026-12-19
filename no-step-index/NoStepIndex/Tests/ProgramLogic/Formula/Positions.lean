module

public import NoStepIndex.Tests.ProgramLogic.Formula.World
public import NoStepIndex.HeapLang.Tactics

/-! # A wrapper of a callback, with its claims in every position

The rules of a claim in a positive, negative or mixed position: the wrapper `indirect l` calls the
callback in the cell `l`, and satisfies its claim if the callback does, as a wand between known
claims (`wrapper_known`) and between plain weakest preconditions (`wrapper_wp`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Formula.Positions
open NoStepIndex.Formula
open Formula.World Iris.Std.LawfulSet
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals

/-- The code of a wand between two claims: the asks of two call claims under a wand. -/
abbrev wandCode (a b : CallClaim) : Code level :=
  (Code.call a).wand (Code.call b)

/-- The claim of a callback: the call `f #()` at the full mask, with the postcondition `p`. -/
abbrev callbackClaim (f : Val) (p : Val → Code level) : CallClaim :=
  World.callClaim ⊤ hl(&f #()) p

/-- The wrapper: load a callback from the cell `l`, and call it. -/
def indirect (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- The claim of the wrapper of the cell `l`, with the postcondition `p`. -/
abbrev wrapperClaim (l : Loc) (p : Val → Code level) : CallClaim := callbackClaim (indirect l) p

/-- The postcondition `True`, as a family of codes. -/
abbrev success : Val → Code level := fun _ => Code.pure True

/-- A call of `f` that opens no invariant: its weakest precondition under the bound
`.rank Rank.zero`, which contains no rank. -/
abbrev isolated (f : Val) : WProp :=
  pwp (.rank Rank.zero) (level.dec World.known) ∅ ⊥ ⊤ hl(&f #())
    (fun _ => iprop(⌜True⌝))

variable (l : Loc) (f : Val) (p : Val → Code level)

theorem wrapper_known :
    l ↦ f ⊢ World.known (callbackClaim f p) -∗ World.known (wrapperClaim l p) := by
  refine theory.mixed_intro fun G _ => ?_
  refine Entails.trans ?_ (theory.valid_of_pure_step (G := G) (e' := hl((!#l) #()))
    purePrimStep_beta)
  iintro ⟨Hx, Hf⟩
  wp_bind
  iapply gwp_load $$ Hx
  iintro -
  iapply pwp_of_callClaim rfl $$ Hf

theorem wrapper_wp : l ↦ f ⊢ plain (callbackClaim f p) -∗ plain (wrapperClaim l p) := by
  iintro Hx Hf Hpre
  iapply gwp_pure_step (e₁ := hl(&(indirect l) #())) (e₂ := hl((!#l) #()))
    purePrimStep_beta
  wp_bind
  iapply gwp_load $$ Hx
  iintro -
  iapply Hf $$ Hpre

theorem wrapper_run_plain :
    l ↦ f ⊢ World.known (callbackClaim f p) -∗ plain (wrapperClaim l p) :=
  (wrapper_wp l f p).trans (wand_mono_left (theory.known_plain _))

/-- The statement of `wrapper_run_plain`, through claims: the two routes meet at the output. -/
theorem wrapper_run_known :
    l ↦ f ⊢ World.known (callbackClaim f p) -∗ plain (wrapperClaim l p) :=
  (wrapper_known l f p).trans (theory.mixed_elim .rfl)

/-- A call that opens no invariant gives a known claim: `.rank Rank.zero` contains no rank. -/
theorem known_of_isolated : isolated f ⊢ World.known (callbackClaim f success) :=
  theory.known_of_fupdLe
    (fun _ _ => fupdLe_below_dec (Rank.zero_le _) fun _ h =>
      absurd h (Std.not_lt.2 (Rank.zero_le _)))
    subset_refl (fun _ _ _ => .rfl)

theorem wrapper_run_isolated :
    (World.known (callbackClaim f success) -∗ World.known (wrapperClaim l success))
      ⊢ isolated f -∗ plain (wrapperClaim l success) :=
  theory.mixed_elim (known_of_isolated f)

theorem wandCode_alloc {E : NSet Name} :
    l ↦ f ⊢ level.fupdAt World.known E E
      ((wandCode (callbackClaim f p) (wrapperClaim l p)).handle ⊤) :=
  (wrapper_known l f p).trans
    ((wandCode (callbackClaim f p) (wrapperClaim l p)).handle_alloc World.known ⊤)

theorem wands_of_pt :
    level.eval World.known (pt l f).form ⊢
      iprop((World.known (callbackClaim f p) -∗ World.known (wrapperClaim l p)) ∧
        (plain (callbackClaim f p) -∗ plain (wrapperClaim l p))) := by
  rw [(pt l f).read World.known]
  exact and_intro (wrapper_known l f p) (wrapper_wp l f p)

end Tests.ProgramLogic.Formula.Positions
end NoStepIndex

end
