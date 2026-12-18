module

public import NoStepIndex.Model.Formula.Reading
public import NoStepIndex.Model.Inv.ProofMode

/-! # The proof mode of the invariant of a code

Iris-Lean's tactic `iinv` opens the handle of the invariant of a code, `p.handle N`
(`Model/Formula/Invariants.lean`), as it opens an invariant of Iris: the body it gives is the
reading of the code at the knowledge of the goal, the proposition a user writes (`Code.Reads`,
`Model/Formula/Reading.lean`), and not the decoder's reading of the label of the formula.

The accessor is `Code.handle_acc` at the knowledge `G` of the goal: from the mask `E`, a masked
update to `E \ N` under the bound of the level at the decoder at `G`, that gives the reading `P G`
and takes it back (`intoAcc_handle`); the side condition is `N ⊆ E`, which `solve_ndisj` closes.
The masked update and the weakest precondition at an atomic expression eliminate it
(`Model/Inv/ProofMode.lean`, `ProgramLogic/WeakestPre/`), and fix `G` and `E`. `iinv N with …`
finds the handle of the namespace `N` among the hypotheses (`intoInv_handle`).

The handle is a definition (`Code.handle`), so instance search indexes these instances by its
constant: the handle of a code built from abbreviations (`Code.or`, `Code.sep`, a library's
`abbrev`) is found as it is written, and not as the invariant of the formula that the code
reduces to, whose accessor (`intoAcc_invAt`) gives the decoder's reading.

## Main statements
`intoInv_handle`, `intoAcc_handle` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Iris.ProofMode ORA

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}
  {L : Level S A B GF r}

/-- `iinv N with …` opens the handle of the namespace `↑N`, Iris-Lean's `Namespace`. -/
instance intoInv_handle (p : Code L) (N : Namespace) : IntoInv (p.handle ↑N) N := {}

set_option synthInstance.checkSynthOrder false in
/-- The handle of the invariant of the code `p` in `N` is an accessor from the mask `E` to
`E \ N` under the bound of the level at the decoder at the knowledge `G` of the goal, whose body
is the reading `P G` of `p` (`Code.handle_acc`). -/
instance intoAcc_handle (p : Code L) {P : (Claim S A (Carrier B GF r) → IProp I B GF) →
    IProp I B GF} [h : p.Reads P] (N : NSet Name) {E : NSet Name}
    {G : Claim S A (Carrier B GF r) → IProp I B GF} :
    IntoAcc (X := Unit) (p.handle N) (N ⊆ E) iprop(True)
      (fupd L.bound (L.dec G) E (E \ N)) (fupd L.bound (L.dec G) (E \ N) E)
      (fun _ => P G) (fun _ => P G) (fun _ => none) where
  into_acc hNE := by
    dsimp only [accessor, Option.getD]
    rw [← h.pred_eq]
    iintro #Hinv -
    imod p.handle_acc G hNE $$ Hinv with ⟨HP, Hclose⟩
    imodintro
    iexists ()
    iframe HP
    iexact Hclose

end Formula
end NoStepIndex

end
