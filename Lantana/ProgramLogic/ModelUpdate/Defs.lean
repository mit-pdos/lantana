/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Temporal

/-! # The masked model update

The model update `mupd β d E₁ E₂ P` of the interface, under the bound `β` at the decoder `d`: a
masked update from `E₁` to `E₂` that may also change the model, at any view of the history and
of the temporal layer, which it keeps. At a position `n` it is the masked update to the empty
mask, the model's update at `n` (`Model.mupdBase β d n`, finitely many rounds against the model)
and the masked update back (`mupdFancy`). Its laws and proof-mode instances are
`Lantana/ProgramLogic/ModelUpdate/Laws.lean`. See `docs/model.md`, §5.

## Main statements
`mupdFancy`, `mupd`, `mupd_elim` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]

/-- The model update at the position `n` between the masks `E₁` and `E₂`: the masked update to
the empty mask, the model's update at `n`, and the masked update to `E₂`. -/
def mupdFancy (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (E₁ E₂ : NSet Name) (n : Nat) (P : iProp B GF) : iProp B GF :=
  fupd β d E₁ ∅ (mupdBase β d n (fupd β d ∅ E₂ P))

variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Iris.ProgramLogic.Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- The model update between the masks `E₁` and `E₂`: at any view of the history and of the
temporal layer, the model update at its position, which gives the view back with `P`. -/
def mupd (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (E₁ E₂ : NSet Name) (P : iProp B GF) : iProp B GF :=
  iprop(∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
    historyTInterp β d h n σ tp -∗ mupdFancy β d E₁ E₂ n iprop(historyTInterp β d h n σ tp ∗ P))

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-- The model update at a view: the model update at its position. -/
theorem mupd_elim (E₁ E₂ : NSet Name) (P : iProp B GF) (h : List (HistEntry Expr State Event))
    (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    mupd β d E₁ E₂ P ⊢ historyTInterp β d h n σ tp -∗
      mupdFancy β d E₁ E₂ n iprop(historyTInterp β d h n σ tp ∗ P) := by
  unfold mupd
  iintro H
  iapply H

end Lantana
