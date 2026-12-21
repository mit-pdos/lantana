/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.GuaranteeRules
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the rules of guarantees

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, under any bound at any
decoder: small uses of the rules of the connectives and of the canonical trace property, and an
implication whose antecedent is a state atom, decided by a state fact. See
`Lantana/ProgramLogic/GuaranteeRules.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.GuaranteeRules

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open scoped Lantana.TrProp
open LantanaTest.ProgramLogic.TraceCells (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  [LProgramG Base GF Exp State Empty Val] [Fairness.Assumptions Nat Exp State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF} {s : Ordinal.{0}}

/-! ## Connectives -/

/-- Pure facts combine. -/
example (φ ψ : Prop) :
    ⊢ guarAt β d s (iprop(⌜φ⌝ ∗ ⌜ψ⌝) : iProp Base GF)
      (⌜φ⌝ₜ ∧ₜ ⌜ψ⌝ₜ : TrProp (EventCfg Exp State Empty)) := by
  iapply guarAt_sep $$ [] []
  · iapply guarAt_pure
  · iapply guarAt_pure

/-- An until is fulfilled by its right formula at once. -/
example (G : TrProp (EventCfg Exp State Empty)) (φ : Prop) :
    ⊢ guarAt β d s (iprop(⌜φ⌝) : iProp Base GF) (G Uₜ ⌜φ⌝ₜ) := by
  iapply guarAt_until_now
  iapply guarAt_pure

/-! ## The canonical trace property -/

/-- The canonical trace property is below every guaranteed one. -/
example (Q : iProp Base GF) :
    TrProp.canonAt (Expr := Exp) (State := State) β d s Q ⊆ ⌜True⌝ₜ :=
  TrProp.canonAt_le guarAt_true

/-- The same, through completeness. -/
example (Q : iProp Base GF) :
    TrProp.canonAt (Expr := Exp) (State := State) β d s Q ⊆ ⌜True⌝ₜ :=
  (guarAt_canon_complete s Q ⌜True⌝ₜ).mp guarAt_true

/-- What is guaranteed at a level is guaranteed at a higher one. -/
example (t : Ordinal.{0}) (hst : s ≤ t) (Q : iProp Base GF) :
    TrProp.canonAt (Expr := Exp) (State := State) β d t Q ⊆ TrProp.canonAt β d s Q :=
  TrProp.canonAt_anti hst Q

/-! ## An implication whose antecedent is a state atom -/

section Imp

/- A flag of the state and a ghost fact tied to it. -/
variable (flag : State → Bool) (flagged : Bool → iProp Base GF)
  [∀ b, StateFact (flagged b) fun σ (_ : ThreadPool Exp) => flag σ = b]

omit [Fairness.Assumptions Nat Exp State] in
/-- A state fact gives its predicate beside the state interpretation and the resource. -/
theorem stateFact_keep (P : iProp Base GF) (φ : State → ThreadPool Exp → Prop) [StateFact P φ]
    (σ : State) (es : List Empty) (tp : ThreadPool Exp) :
    stateInterp σ es tp ∗ P ⊢ (stateInterp σ es tp ∗ P) ∗ ⌜φ σ tp⌝ :=
  persistent_entails_left (StateFact.state_fact σ es tp)

/-- Where the flag is not set, the ghost fact gives a resource `Q`: its guarantee is one of the
implication from the atom of the unset flag. -/
example (Q : iProp Base GF) (G : TrProp (EventCfg Exp State Empty)) (hQ : ⊢ guarAt β d s Q G) :
    ⊢ guarAt β d s iprop(∃ b, flagged b ∗ (⌜b = false⌝ → Q))
      (TrProp.state (fun σ _ => flag σ = false) →ₜ G) := by
  refine hQ.trans (guarAt_imp_state _ _ _ fun σ es tp hσ => ?_)
  iintro ⟨Hs, %b, Hf, HQ⟩
  icases stateFact_keep (flagged b) _ σ es tp $$ [Hs Hf] with ⟨⟨Hs, -⟩, %hb⟩
  · iframe
  iframe Hs
  iapply HQ
  ipureintro
  rw [← hb, hσ]

/-- The atom of a state fact is guaranteed at any level. -/
example (b : Bool) :
    ⊢ guarAt β d s (flagged b) (TrProp.state (Event := Empty) fun σ _ => flag σ = b) :=
  guarAt_stateFact (flagged b) _

/-- An antecedent that reads the events so far. -/
example (φ : State → List Empty → ThreadPool Exp → Prop) (P Q : iProp Base GF)
    (G : TrProp (EventCfg Exp State Empty))
    (hφ : ∀ σ es tp, φ σ es tp → stateInterp σ es tp ∗ P ⊢ stateInterp σ es tp ∗ Q)
    (hQ : ⊢ guarAt β d s Q G) :
    ⊢ guarAt β d s P (TrProp.stateEvents φ →ₜ G) :=
  hQ.trans (guarAt_imp_stateEvents φ P Q hφ)

end Imp

end LantanaTest.ProgramLogic.GuaranteeRules
