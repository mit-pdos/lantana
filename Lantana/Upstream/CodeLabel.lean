/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import NoStepIndex.Model.Formula.Meaning

/-! # A code at its label

The label of the formula of a code `p` at a level of the rank `r` is `⟨r, p.form⟩`. The decoder of
the level at a knowledge reads it as the meaning of the code, and the invariant at it is the handle
of the code, so that the rules of a token that holds a label (`Lantana/Upstream/InvAt.lean`) apply
to the label of a code. Under the package's binders and names and in its namespace.

## Main statements
`Code.dec_form`, `Code.dec_means`, `Code.invAt_form` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}

/-- The decoder of a level at a knowledge reads the label of the formula of a code, at the rank
of the level, as the meaning of the code there. -/
theorem Code.dec_form (p : Code L) (G : L.Know) : L.dec G ⟨r, p.form⟩ = p.pred G :=
  (L.interp_self G p.form).trans (p.read G)

/-- `Code.dec_form` with the meaning that instance search computes. -/
theorem Code.dec_means (p : Code L) {P : L.PredK} [h : p.Means P] (G : L.Know) :
    L.dec G ⟨r, p.form⟩ = P G :=
  h.pred_eq ▸ p.dec_form G

/-- The invariant at the label of the formula of a code is the handle of the code. -/
theorem Code.invAt_form [InvIn GF (Form S A)] (p : Code L) (N : NSet Name) :
    invAt N (⟨r, p.form⟩ : Label I B GF (Form S A)).1
      (⟨r, p.form⟩ : Label I B GF (Form S A)).2 = p.handle N :=
  (p.handle_eq N).symm

end Formula
end NoStepIndex

end
