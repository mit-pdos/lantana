import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.HeapLang.Tactics

/-! # A wrapper of a callback, with its claims in every position

The rules of a claim in a positive, negative or mixed position (`docs/two-foundations.md` §5,
"Positions and replacement") at the world of `Examples/ProgramLogic/Formula/World.lean`. The
wrapper `indirect x` loads a callback from the cell `x` and calls it; from the cell it satisfies
its claim whenever the callback satisfies its own, proved twice: as a wand between known claims,
a mixed position (`wrapper_known`, `Theory.mixed_intro`), and as a wand between plain weakest
preconditions, in the program logic alone (`wrapper_wp`). The two meet when the output is used.
The converse, from the second wand to the first, would need a bridge at its output, which this
world does not have in general (`Examples/ProgramLogic/Formula/PlainNotKnown.lean`). A wand
between two claims is also a code (`wandCode`), deposited into an invariant. -/

noncomputable section

namespace NoStepIndex
namespace Formula.Positions
open Formula.World
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals

/-- The code of a wand between two claims: two call leaves under a wand. The meaning is
stated. -/
abbrev wandCode (a b : C) : Encoded level :=
  ((Encoded.call a).wand (Encoded.call b)).stated
    fun G => iprop(G (Claim.inject a) -∗ G (Claim.inject b))

/-- The claim of a callback: the call `f #()` at the full mask, with the postcondition the family
of codes `Q`. -/
abbrev task (f : Val) (Q : Val → Encoded level) : C := Encoded.claim full hl(v(&f) #()) Q

/-- The wrapper: load a callback from the cell `x`, and call it. -/
def indirect (x : Loc) : Val := hl_val(λ _, (!#x) #())

/-- The claim of the wrapper of the cell `x`, with the postcondition `Q`. -/
abbrev wrapper (x : Loc) (Q : Val → Encoded level) : C := task (indirect x) Q

/-- The postcondition `True`, as a family of codes. -/
abbrev success : Val → Encoded level := fun _ => Encoded.fact True

/-- A call of `f` that opens no invariant: the plain weakest precondition of `f #()` over the
empty domain, at the empty mask, with the postcondition `True`. -/
abbrev isolated (f : Val) : Logic :=
  pwp NSet.empty (level.dec World.known) ∅ ⊥ NSet.empty hl(v(&f) #()) (fun _ => iprop(⌜True⌝))

variable (x : Loc) (f : Val) (Q : Val → Encoded level)

theorem wrapper_known :
    x ↦ f ⊢ World.known (Claim.inject (task f Q)) -∗ World.known (Claim.inject (wrapper x Q)) := by
  refine theory.mixed_intro fun G _ => ?_
  refine Entails.trans ?_ (theory.valid_of_pure_step masks ∅ (G := G) (e' := hl((!#x) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial))
  iintro ⟨Hx, Hf⟩
  hl_bind
  iapply gwp_load $$ Hx
  iintro -
  iapply pwp_of_claim (L := level) masks ∅ (G := G) (E := full) (p := Q) rfl
  iexact Hf

theorem wrapper_wp : x ↦ f ⊢ plain (task f Q) -∗ plain (wrapper x Q) := by
  iintro Hx Hf
  iapply gwp_pure_step (e₁ := hl(v(&(indirect x)) #())) (e₂ := hl((!#x) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
  hl_bind
  iapply gwp_load $$ Hx
  iintro -
  iexact Hf

theorem wrapper_run_plain : x ↦ f ⊢ World.known (Claim.inject (task f Q)) -∗ plain (wrapper x Q) :=
  (wrapper_wp x f Q).trans (wand_mono_left (theory.run masks ∅ _))

/-- The statement of `wrapper_run_plain`, from the proof through claims (`Theory.mixed_elim`):
the routes by a negative and by a mixed position meet at the output. -/
theorem wrapper_run_known : x ↦ f ⊢ World.known (Claim.inject (task f Q)) -∗ plain (wrapper x Q) :=
  (wrapper_known x f Q).trans (theory.mixed_elim masks ∅ .rfl)

/-- A call that opens no invariant gives a known claim: every global world extends the empty one
(`Theory.known_of_subWorld`). -/
theorem known_of_isolated : isolated f ⊢ World.known (Claim.inject (task f success)) :=
  theory.known_of_subWorld masks ∅ (S₀ := NSet.empty) (E₀ := NSet.empty)
    (fun _ _ => SubWorld.of_subset_decAgree (NSet.empty_subset _) fun _ _ hk _ => hk.elim)
    (NSet.empty_subset _) (fun _ _ _ => .rfl)

theorem wrapper_run_isolated :
    (World.known (Claim.inject (task f success)) -∗ World.known (Claim.inject (wrapper x success)))
      ⊢ isolated f -∗ plain (wrapper x success) :=
  theory.mixed_elim masks ∅ (known_of_isolated f)

theorem deposit {E : NSet (IName Ordinal.{0})} :
    x ↦ f ⊢ fupd domain (level.dec World.known) E E
      ((wandCode (task f Q) (wrapper x Q)).handle NSet.univ) :=
  (wrapper_known x f Q).trans
    ((wandCode (task f Q) (wrapper x Q)).handle_alloc World.known NSet.infinite_univ)

theorem withdraw_native :
    level.eval World.known (pt x f).form ⊢
      iprop((World.known (Claim.inject (task f Q)) -∗ World.known (Claim.inject (wrapper x Q))) ∧
        (plain (task f Q) -∗ plain (wrapper x Q))) := by
  rw [(pt x f).read World.known]
  exact and_intro (wrapper_known x f Q) (wrapper_wp x f Q)

end Formula.Positions
end NoStepIndex

end
