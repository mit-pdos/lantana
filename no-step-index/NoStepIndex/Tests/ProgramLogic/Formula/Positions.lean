module

public import NoStepIndex.Tests.ProgramLogic.Formula.World
public import NoStepIndex.HeapLang.Tactics

/-! # A wrapper of a callback, with its claims in every position

A test of the rules of a claim in a positive, negative or mixed position (`docs/two-foundations.md`
§5, "Positions and replacement") at the world of `Tests/ProgramLogic/Formula/World.lean`. The
wrapper `indirect l` loads a callback from the cell `l` and calls it; from the cell it satisfies its
claim whenever the callback satisfies its own, proved twice: as a wand between known claims, a mixed
position (`wrapper_known`, `Theory.mixed_intro`), and as a wand between plain weakest preconditions,
in the program logic alone (`wrapper_wp`). The two meet when the output is used. The converse, from
the second wand to the first, would need a bridge at its output, which this world does not have in
general (`Limits/ProgramLogic/PlainNotKnown.lean`). A wand between two claims is also a code
(`wandCode`), deposited into an invariant (`wandCode_alloc`). -/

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

/-- The claim of a callback: the call `f #()` at the full mask, with the postcondition the family
of codes `p`. -/
abbrev callbackClaim (f : Val) (p : Val → Code level) : CallClaim :=
  World.callClaim NSet.univ hl(v(&f) #()) p

/-- The wrapper: load a callback from the cell `l`, and call it. -/
def indirect (l : Loc) : Val := hl_val(λ _, (!#l) #())

/-- The claim of the wrapper of the cell `l`, with the postcondition `p`. -/
abbrev wrapperClaim (l : Loc) (p : Val → Code level) : CallClaim := callbackClaim (indirect l) p

/-- The postcondition `True`, as a family of codes. -/
abbrev success : Val → Code level := fun _ => Code.pure True

/-- A call of `f` that opens no invariant: the plain weakest precondition of `f #()` under the
bound `.rank Rank.zero`, which contains no rank, at the full mask, with the postcondition
`True`. -/
abbrev isolated (f : Val) : WProp :=
  pwp (.rank Rank.zero) (level.dec World.known) ∅ ⊥ NSet.univ hl(v(&f) #())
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
  iapply gwp_pure_step (e₁ := hl(v(&(indirect l)) #())) (e₂ := hl((!#l) #()))
    purePrimStep_beta
  wp_bind
  iapply gwp_load $$ Hx
  iintro -
  iapply Hf $$ Hpre

theorem wrapper_run_plain :
    l ↦ f ⊢ World.known (callbackClaim f p) -∗ plain (wrapperClaim l p) :=
  (wrapper_wp l f p).trans (wand_mono_left (theory.known_plain _))

/-- The statement of `wrapper_run_plain`, from the proof through claims (`Theory.mixed_elim`):
the routes by a negative and by a mixed position meet at the output. -/
theorem wrapper_run_known :
    l ↦ f ⊢ World.known (callbackClaim f p) -∗ plain (wrapperClaim l p) :=
  (wrapper_known l f p).trans (theory.mixed_elim .rfl)

/-- A call that opens no invariant gives a known claim: the bound `.rank Rank.zero` contains no
rank, so the masked updates under it at the decoder at what is known are masked updates under the
larger bound of the level at the decoder of every knowledge (`fupdLe_below_dec`,
`Theory.known_of_fupdLe`). -/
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
      ((wandCode (callbackClaim f p) (wrapperClaim l p)).handle NSet.univ) :=
  (wrapper_known l f p).trans
    ((wandCode (callbackClaim f p) (wrapperClaim l p)).handle_alloc World.known NSet.univ)

theorem wands_of_pt :
    level.eval World.known (pt l f).form ⊢
      iprop((World.known (callbackClaim f p) -∗ World.known (wrapperClaim l p)) ∧
        (plain (callbackClaim f p) -∗ plain (wrapperClaim l p))) := by
  rw [(pt l f).read World.known]
  exact and_intro (wrapper_known l f p) (wrapper_wp l f p)

end Tests.ProgramLogic.Formula.Positions
end NoStepIndex

end
