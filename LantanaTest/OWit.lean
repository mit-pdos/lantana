/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Cameras

/-! Tests for the ghost state of witnesses at the closed world of `LantanaTest.Cameras`: the
allocation of `owit`, and the allocation of a witness. -/

namespace LantanaTest.OWit

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model

/-- The closed world. -/
noncomputable abbrev TestGF : WorldSig := Cameras.modelSig Empty Empty Empty Empty

section
variable [OSatGS TestGF.G]

example : ⊢@{IProp TestGF} |==> ∃ _ : OWitGS TestGF.G, owit ∅ :=
  owit_alloc

/-- Allocate the witnesses and one assigned witness at id `0` with bound `1`; its bound is
persistent and its credits are below the bound. -/
example : ⊢@{IProp TestGF} |==> ∃ _ : OWitGS TestGF.G,
    owit (insert ∅ 0 (.assigned (1 : Ordinal.{1}))) ∗ OWit.bound 0 (1 : Ordinal.{1}) := by
  imod owit_alloc with ⟨%G, Hw⟩
  imod @owit_alloc_witness_assigned _ _ _ _ G ∅ 0 (get?_empty 0) (1 : Ordinal.{1}) $$ Hw
    with ⟨Hw, #Hb⟩
  imodintro
  iexists G
  iframe Hw
  iexact Hb

example [OWitGS TestGF.G] (k : OblId) (a b : Ordinal.{1}) :
    OWit.bound k a ∗ OWit.cred k b ⊢@{IProp TestGF} ⌜b ≤ a⌝ :=
  OWit.compare k a b

end

end LantanaTest.OWit
