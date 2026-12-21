/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Model.World

/-! # Tests of the ghost state of witnesses

At the base of `LantanaTest/Model/World.lean`, in both copies of the cells of the witnesses:
`owit` from the initial authority, the allocation of a witness, and the comparison of credits
with the bound. See `Lantana/Model/Ghost/OWit.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Model.Ghost.OWit

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal Lantana Lantana.Model
open LantanaTest.Model.World (Base)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

example : OWit.namesAuth ModelIn.wit ∅ ⊢@{iProp Base GF} owit ModelIn.wit ∅ :=
  owit_init

/-- One assigned witness at id `0` with bound `1`; its bound is persistent. -/
example : OWit.namesAuth ModelIn.wit ∅ ⊢@{iProp Base GF}
    |==> (owit ModelIn.wit (insert ∅ 0 (.assigned (1 : Ordinal.{1}))) ∗
      OWit.bound ModelIn.wit 0 (1 : Ordinal.{1})) := by
  iintro H
  ihave Hw := owit_init $$ H
  imod owit_alloc_witness_assigned (get?_empty 0) (1 : Ordinal.{1}) $$ Hw with ⟨Hw, #Hb⟩
  imodintro
  iframe Hw
  iexact Hb

/-- The copy for fairness is a second map of names: a witness in each copy, at one id. -/
example : OWit.namesAuth ModelIn.wit ∅ ∗ OWit.namesAuth ModelIn.fairWit ∅ ⊢@{iProp Base GF}
    |==> (OWit.bound ModelIn.wit 0 (1 : Ordinal.{1}) ∗
      OWit.bound ModelIn.fairWit 0 (2 : Ordinal.{1})) := by
  iintro ⟨H₁, H₂⟩
  imod OWit.names_alloc (get?_empty 0) (1 : Ordinal.{1}) $$ H₁ with ⟨%γ₁, -, Hb₁, -⟩
  imod OWit.names_alloc (get?_empty 0) (2 : Ordinal.{1}) $$ H₂ with ⟨%γ₂, -, Hb₂, -⟩
  imodintro
  iframe Hb₁ Hb₂

example (k : OblId) (a b : Ordinal.{1}) :
    OWit.bound ModelIn.fairWit k a ∗ OWit.cred ModelIn.fairWit k b ⊢@{iProp Base GF} ⌜b ≤ a⌝ :=
  OWit.cred_le_bound k a b

end LantanaTest.Model.Ghost.OWit
