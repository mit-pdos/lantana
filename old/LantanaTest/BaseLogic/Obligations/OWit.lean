/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Trace.Cameras

/-! # Tests of the ghost state of witnesses

At the closed world of `LantanaTest.Trace.Cameras`: the allocation of `owit` and of a witness,
and the comparison of credits with the bound.
See `Lantana/BaseLogic/Obligations/OWit.lean`. -/

namespace LantanaTest.BaseLogic.Obligations.OWit

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model

/-- The closed world. -/
noncomputable abbrev TestGF : WorldSig := Trace.Cameras.modelSig Empty Empty Empty Empty

section
variable [OSatGS TestGF]

example : ⊢@{IProp TestGF} |==> ∃ _ : OWitGS TestGF, owit ∅ :=
  owit_alloc

/-- One assigned witness at id `0` with bound `1`; its bound is persistent. -/
example : ⊢@{IProp TestGF} |==> ∃ _ : OWitGS TestGF,
    owit (insert ∅ 0 (.assigned (1 : Ordinal.{1}))) ∗ OWit.bound 0 (1 : Ordinal.{1}) := by
  imod owit_alloc with ⟨%G, Hw⟩
  imod @owit_alloc_witness_assigned _ _ _ _ G ∅ 0 (get?_empty 0) (1 : Ordinal.{1}) $$ Hw
    with ⟨Hw, #Hb⟩
  imodintro
  iexists G
  iframe Hw
  iexact Hb

example [OWitGS TestGF] (k : OblId) (a b : Ordinal.{1}) :
    OWit.bound k a ∗ OWit.cred k b ⊢@{IProp TestGF} ⌜b ≤ a⌝ :=
  OWit.cred_le_bound k a b

end

end LantanaTest.BaseLogic.Obligations.OWit
