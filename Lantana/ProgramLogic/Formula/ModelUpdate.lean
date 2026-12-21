/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Model.Formula.Syntax
public import Lantana.ProgramLogic.ModelUpdate.Defs

/-! # The model update of a level

The model update of a level `L` of the formula layer at a knowledge `G`, under the bound of the
level at the decoder at `G` (`Level.mupdAt`): the update of Lantana's rules at a level, beside
the package's masked update `Level.fupdAt`. It is reducible, so that the rules of `mupd` apply
to it as they are.

## Main statements
`Level.mupdAt` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{2}} [InvIn GF (Form S A)] {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- The model update of a level at the knowledge `G`, under its bound and at its decoder. -/
abbrev Level.mupdAt (L : Level S A B GF r) (G : L.Know) (E₁ E₂ : NSet Name) (P : iProp B GF) :
    iProp B GF :=
  Lantana.mupd L.bound (L.dec G) E₁ E₂ P

end Formula
end NoStepIndex

end
