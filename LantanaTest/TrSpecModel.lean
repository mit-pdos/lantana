/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Cameras

/-! Tests for the model at the closed world of `LantanaTest.Cameras` over HeapLang: the
allocation of the model at ghost names, over the invariant state of the world. -/

namespace LantanaTest.TrSpecModel

open Iris Iris.BI Lantana Lantana.Model Lantana.HeapLang

/-- The closed world over HeapLang. -/
noncomputable abbrev TestGF : WorldSig := Cameras.modelSig Empty Exp State Empty

example (crashed : ThreadId → Prop) :
    ⊢@{IProp TestGF} |==> ∃ γ : ModelNames, letI := ModelGS.ofNames (GF := TestGF) (Idx := Empty) γ
      iprop(modelInterp [(0, ∅)] 0 ∅ ∅ ∅ 0 0 crashed ∗ OFair.counts fun _ => some 0) :=
  modelInterp_alloc_names 0 crashed

end LantanaTest.TrSpecModel
