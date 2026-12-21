/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.ModelUpdate.Laws
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the masked model update

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, at any decoder: the
model update elaborates with no annotation of the language, which the base gives, and at a view
it is the model update at the position of the view. At the bound `⊤` of a closed proof, the proof
mode introduces it, composes two of them, eliminates masked and basic updates in it, frames
resources into it, opens a mask around it, and lifts a model update at every position into it;
under any bound, a read of the model is one. See `Lantana/ProgramLogic/ModelUpdate/Defs.lean` and
`Lantana/ProgramLogic/ModelUpdate/Laws.lean`. -/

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

/-! ## The proof mode at the bound of a closed proof -/

/-- Introduced, composed and framed: a model update, then one that consumes its result, with a
resource framed into the goal and a pure fact introduced. -/
example (E : NSet Name) (P Q R : iProp Base GF) :
    mupd ⊤ d E E P ∗ (P -∗ mupd ⊤ d E E Q) ∗ R ⊢ mupd ⊤ d E E iprop(Q ∗ R ∗ ⌜1 = 1⌝) := by
  iintro ⟨HP, HPQ, HR⟩
  imod HP with HP
  imod HPQ $$ HP with HQ
  iframe HQ HR
  imodintro
  ipureintro
  rfl

/-- Eliminated: a basic update and a masked update that opens a mask, in a model-update goal; the
rest is a model update that closes it, applied to the result. -/
example (E N : NSet Name) (P Q : iProp Base GF) :
    (|==> P) ∗ (P -∗ fupd ⊤ d E (E \ N) Q) ∗ (Q -∗ mupd ⊤ d (E \ N) E emp) ⊢
      mupd ⊤ d E E emp := by
  iintro ⟨HP, HPQ, Hk⟩
  imod HP with HP
  imod HPQ $$ HP with HQ
  iapply Hk $$ HQ

/-- Two model updates at one mask split a separating goal; a disjunction and an existential are
introduced under the update. -/
example (E : NSet Name) (P Q : iProp Base GF) :
    mupd ⊤ d E E P ∗ mupd ⊤ d E E Q ⊢
      mupd ⊤ d E E iprop(∃ n : Nat, ⌜n = 0⌝ ∗ (False ∨ P ∗ Q)) := by
  iintro ⟨HP, HQ⟩
  iexists 0
  imod HP with HP
  imod HQ with HQ
  imodintro
  isplitr
  · ipureintro
    rfl
  iright
  iframe HP HQ

/-- A model update at every position is one at any mask, and a model update at a smaller mask is
one at a larger. -/
example (E₁ E₂ : NSet Name) (h : E₁ ⊆ E₂) (P : iProp Base GF) :
    (∀ n, mupdBase ⊤ d n P) ⊢ mupd ⊤ d E₂ E₂ P := by
  iintro H
  iapply mupd_mask_mono h
  iapply mupd_of_base E₁ P $$ H

/-! ## Reads of the model -/

/-- A read of the model at any view that keeps the view is a model update. -/
example (E : NSet Name) (P : iProp Base GF) (hP : ⊢ P) : ⊢ mupd β d E E P := by
  iapply mupd_read
  iintro %h %n %σ %tp %g %v %Ω %W %FW %tc %crashed HI TI MI
  iframe MI
  imodintro
  iframe HI TI
  iapply hP

end LantanaTest.ProgramLogic.ModelUpdate
