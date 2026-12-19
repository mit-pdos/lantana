module

public import NoStepIndex.Model.Formula.Meaning
public import NoStepIndex.ProofMode.Invariants

/-! # The proof mode of the invariant of a code

Iris-Lean's `iinv` opens the handle of the invariant of a code, `p.handle N`, with what the code
means at the knowledge of the goal (`Code.Means`) as body, not the decoder's reading.

- `iinv N with …` finds the handle of the namespace `N` among the hypotheses.
- The accessor goes from the mask `E` to `E \ N` at the knowledge `G` of the goal; `N ⊆ E` is
  closed by `solve_ndisj`. The masked update and the weakest precondition at an atomic expression
  eliminate it, and fix `G` and `E`. -/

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
instance intoAcc_handle (p : Code L) {P : L.PredK} [h : p.Means P] (N : NSet Name)
    {E : NSet Name} {G : L.Know} :
    IntoAcc (X := Unit) (p.handle N) (N ⊆ E) iprop(True)
      (L.fupdAt G E (E \ N)) (L.fupdAt G (E \ N) E)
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
