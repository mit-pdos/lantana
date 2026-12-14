import NoStepIndex.Examples.ProgramLogic.Formula.World
import NoStepIndex.HeapLang.Tactics

/-! # A wrapper of a callback, with its claims in every position

The rules of a claim in a positive, negative or mixed position
(`ProgramLogic/Knowledge/Positions.lean`, `docs/two-foundations.md` §5, "Positions and
replacement") at work at the HeapLang world of the formula language
(`Examples/ProgramLogic/Formula/World.lean`). The rules are those of the generic file, at the
claims of the level; nothing is restated.

**The wrapper.** `indirect x` loads a callback from the cell `x` and calls it. The claim
`task f Q` is about the call `f #()` at the full mask, with the postcondition the family of codes
`Q` (`Encoded.claim`), and the claim of the wrapper `wrapper x Q` is the same about `indirect x`.
From the cell `x ↦ f`, the wrapper satisfies its claim whenever `f` satisfies its own. This is
proved twice.

* **Through claims** (`wrapper_known`): a wand from the known claim of `f` to the known claim of
  the wrapper, a mixed position, introduced by `Claims.mixed_intro`. At every global knowledge
  `G`, the input is a claim of `G`, and after the β-step of the wrapper and the load it runs by
  the licence of `G` (`Claims.pwp_of_claim`). The postcondition `Q` is any family of codes: it
  may contain call leaves, read at `G`.
* **Through weakest preconditions at what is known** (`wrapper_wp`): a wand between the plain
  weakest preconditions at what is known (`plain c`, the weakest precondition at what is known of
  the expression of `c` with its postcondition read at what is known). This is a proof in the
  program logic alone, which uses no rule of knowledge. The family `plain` is `Level.plainWp`
  (`ProgramLogic/Formula/Formula.lean`), by `rfl`.

The two meet when the output is used. The input of the wand between plain weakest preconditions
is in a negative position: it takes the known claim for free, since a known claim runs
(`Level.run`, `wrapper_run_plain`). The output of the wand between claims runs (`Claims.mixed_elim`,
`wrapper_run_known`), also from a call of `f` that opens no invariant, which gives the known
claim of `f` (`known_of_isolated`, `wrapper_run_isolated`). The converse, from the wand between
plain weakest preconditions to the wand between claims, is a deposit with a bridge at its output
(`Claims.deposit`): from the plain weakest precondition of the wrapper at what is known to its
known claim (`Claims.stable_call`). At this world there is none in general: the decoder and the
postcondition read their call leaves at the knowledge, and a global knowledge may hold more than
what is known (`Examples/ProgramLogic/Formula/PlainNotKnown.lean` refutes the bridge for a
load). So the wand between claims is proved through claims.

**In a formula.** A wand between two claims is a code: two call leaves under a wand
(`wandCode`), its meaning stated. The wand of the wrapper, as a code, is deposited into an
invariant from the cell alone (`deposit`, `Encoded.inv_alloc`). The cell itself is a native leaf
(`pt x f`): read back at what is known, it is the cell, and it gives the wrapper in either form
(`withdraw_native`).

| Statement | Here |
|---|---|
| the plain weakest precondition at what is known | `plain` |
| the code of a wand between two claims | `wandCode` |
| the claims of a callback and of its wrapper | `task`, `indirect`, `wrapper` |
| the wrapper, through claims (mixed position) | `wrapper_known` |
| the wrapper, through weakest preconditions at what is known | `wrapper_wp` |
| the wand between the `plain` takes the known claim (negative position) | `wrapper_run_plain` |
| the output of the wand between claims runs | `wrapper_run_known` |
| a call that opens no invariant gives a known claim | `isolated`, `known_of_isolated` |
| the output of the wand between claims runs from it | `wrapper_run_isolated` |
| deposit the wand between claims into an invariant | `deposit` |
| the native cell, read at what is known, gives either wand | `withdraw_native` | -/

noncomputable section

namespace NoStepIndex
namespace Formula.Positions
open Formula.World
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals

/-- The plain weakest precondition at what is known of the claim `c` (`Claims.plain`): the
weakest precondition of its expression at its mask, over the decoder at what is known, against
the empty interface, with its postcondition read at what is known. It is the weakest
precondition at what is known of the claim, `Level.plainWp`, by `rfl`. -/
abbrev plain (c : C) : Logic := claims.plain domain World.known c

/-- **The code of a wand between two claims**: two call leaves under a wand. The meaning is
stated. -/
abbrev wandCode (a b : C) : Encoded level :=
  ((Encoded.call a).wand (Encoded.call b)).stated fun G => iprop(G a -∗ G b)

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
  pwp NSet.empty (claims.dec World.known) ∅ ⊥ NSet.empty hl(v(&f) #()) (fun _ => iprop(⌜True⌝))

variable (x : Loc) (f : Val) (Q : Val → Encoded level)

/-- **The wrapper, through claims.** From the cell, a wand from the known claim of `f` to the
known claim of the wrapper (`Claims.mixed_intro`): at every global knowledge, after the β-step
and the load, the claim of `f` of the knowledge runs by its licence. -/
theorem wrapper_known : x ↦ f ⊢ World.known (task f Q) -∗ World.known (wrapper x Q) := by
  refine Claims.mixed_intro (A := claims) (S := domain) (J := ∅) fun G hG => ?_
  refine Entails.trans ?_ (Claims.valid_of_pure_step (A := claims) (S := domain) (J := ∅)
    (G := G) (c := wrapper x Q) (e' := hl((!#x) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial))
  iintro ⟨Hx, Hf⟩
  hl_bind
  iapply gwp_load $$ Hx
  iintro -
  iapply Claims.pwp_of_claim (A := claims) (S := domain) (J := ∅) (G := G) (c := task f Q) rfl
  iexact Hf

/-- **The wrapper, through weakest preconditions at what is known.** From the cell, a wand
between the plain weakest preconditions at what is known: a proof in the program logic alone. -/
theorem wrapper_wp : x ↦ f ⊢ plain (task f Q) -∗ plain (wrapper x Q) := by
  iintro Hx Hf
  iapply gwp_pure_step (e₁ := hl(v(&(indirect x)) #())) (e₂ := hl((!#x) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial)
  hl_bind
  iapply gwp_load $$ Hx
  iintro -
  iexact Hf

/-- **The input of the wand between plain weakest preconditions takes the known claim**, a
negative position: a known claim runs (`Level.run`). From the cell, the known claim of `f` gives
the plain weakest precondition of the wrapper at what is known. -/
theorem wrapper_run_plain : x ↦ f ⊢ World.known (task f Q) -∗ plain (wrapper x Q) :=
  (wrapper_wp x f Q).trans (wand_mono_left (level.run _))

/-- **The output of the wand between claims runs** (`Claims.mixed_elim`). It is the statement of
`wrapper_run_plain`, from the proof through claims: the two routes, by a negative and by a mixed
position, meet at the output. -/
theorem wrapper_run_known : x ↦ f ⊢ World.known (task f Q) -∗ plain (wrapper x Q) :=
  (wrapper_known x f Q).trans (Claims.mixed_elim (A := claims) .rfl)

/-- **A call that opens no invariant gives a known claim**: every global world extends the empty
one (`Claims.known_of_subWorld`). -/
theorem known_of_isolated : isolated f ⊢ World.known (task f success) :=
  Claims.known_of_subWorld claims (c := task f success) (S₀ := NSet.empty) (E := NSet.empty)
    (fun _ _ => SubWorld.of_subset_decAgree (NSet.empty_subset _) fun _ _ hk _ => hk.elim)
    (NSet.empty_subset _) (fun _ _ _ => .rfl)

/-- **The output of the wand between claims runs from a call that opens no invariant**
(`Claims.mixed_elim`, `known_of_isolated`). -/
theorem wrapper_run_isolated :
    (World.known (task f success) -∗ World.known (wrapper x success)) ⊢
      isolated f -∗ plain (wrapper x success) :=
  Claims.mixed_elim (A := claims) (known_of_isolated f)

/-- **Deposit the wand between claims into an invariant**, from the cell: the code of the wand,
read at what is known (`Encoded.inv_alloc`). -/
theorem deposit {E : NSet (IName Ordinal.{0})} :
    x ↦ f ⊢ fupd domain (claims.dec World.known) E E
      ((wandCode (task f Q) (wrapper x Q)).handle NSet.univ) :=
  (wrapper_known x f Q).trans
    ((wandCode (task f Q) (wrapper x Q)).inv_alloc World.known NSet.infinite_univ)

/-- **The native cell, read at what is known, gives either wand**: a native leaf reads as itself
(`Encoded.read`), and the cell gives the wand between claims and the one between plain weakest
preconditions. -/
theorem withdraw_native :
    level.eval World.known (pt x f).form ⊢
      iprop((World.known (task f Q) -∗ World.known (wrapper x Q)) ∧
        (plain (task f Q) -∗ plain (wrapper x Q))) := by
  rw [(pt x f).read World.known]
  exact and_intro (wrapper_known x f Q) (wrapper_wp x f Q)

end Formula.Positions
end NoStepIndex

end
