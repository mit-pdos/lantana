/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.ModelUpdate.Defs
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the masked model update

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, under any bound at any
decoder: the model update elaborates with no annotation of the language, which the base gives,
and at a view it is the model update at the position of the view.
See `Lantana/ProgramLogic/ModelUpdate/Defs.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.ModelUpdate

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open LantanaTest.ProgramLogic.TraceCells (Base Entry)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  [LProgramG Base GF Exp State Empty Val] [Fairness.Assumptions Nat Exp State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}

/-- At a view, the model update is the model update at its position, which gives the view back;
the language is found from the base. -/
example (E₁ E₂ : NSet Name) (P : iProp Base GF) (h : List (HistEntry Exp State Empty))
    (n : Nat) (σ : State) (tp : ThreadPool Exp) :
    mupd β d E₁ E₂ P ∗ historyTInterp β d h n σ tp ⊢
      mupdFancy β d E₁ E₂ n iprop(historyTInterp β d h n σ tp ∗ P) := by
  iintro ⟨H, HT⟩
  iapply mupd_elim E₁ E₂ P h n σ tp $$ H HT

end LantanaTest.ProgramLogic.ModelUpdate
