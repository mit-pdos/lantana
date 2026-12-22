/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.CertDischarge

/-! # Tests of the discharge before a store

The program `main` and the initial heap; the guarantees inferred for the parts of the resource
`mainRes`, each the conjunct of `gMain` it stands for, the content of the first commitment keeping
its nested always and eventually; and the closed theorems of
`Lantana.HeapLang.Examples.CertDischarge`, which depend on the standard axioms only. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Examples.CertDischarge
open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Examples.CertDischarge
open scoped Lantana.HeapLang.Sig Lantana.TrProp

/-- `main` stores `1`, then `2`, into its first argument. -/
example : main = hl_val(λ x y, x ← #1; x ← #2; #()) := rfl

/-- The initial heap holds `0` at `x` and `7` at `y`. -/
example : σ0.get? x0 = some (some v0) ∧ σ0.get? y0 = some (some v7) := by
  simp only [State.get?, Iris.Std.LawfulPartialMap.get?_insert]
  decide

section Guarantees
variable {S : Sig} (G : S.Know) (x y : Loc) (kq kf : OblId)

/-- The first commitment: eventually `x ↦ 1`, the always of `y ↦ 7` and the eventually of
`x ↦ 2`. -/
example :
    TrProp.inferredAt S.bound (S.level.dec G) 2 (finallyI 1 qN kq 1 (cdQ (S := S) x y kf)) =
      ◇ₜ (pointsToTr x v1 ∧ₜ □ₜ pointsToTr y v7 ∧ₜ ◇ₜ pointsToTr x v2) :=
  rfl

/-- The nested commitment: eventually `x ↦ 2`. -/
example :
    TrProp.inferredAt S.bound (S.level.dec G) 2 (finallyI 0 fN kf 1 (x ↦ v2) : S.iProp) =
      ◇ₜ pointsToTr x v2 :=
  rfl

/-- The initial heap: `x ↦ 0` and `y ↦ 7`. -/
example :
    TrProp.inferredAt S.bound (S.level.dec G) 2 (iprop(x ↦ v0 ∗ y ↦ v7) : S.iProp) =
      (pointsToTr x v0 ∧ₜ pointsToTr y v7) :=
  rfl

end Guarantees

/--
info: 'Lantana.HeapLang.Examples.CertDischarge.adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adequacy

/--
info: 'Lantana.HeapLang.Examples.CertDischarge.safety_adequacy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety_adequacy

/--
info: 'Lantana.HeapLang.Examples.CertDischarge.liveness_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.HeapLang.Examples.CertDischarge

end
