/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Mask.Invariants

/-! # Tests of the `CoPset` layer at a closed world

At `I := Nat`, any base `B`, no application labels (`U₀`) and the empty interpretation `D₀`:
allocate `inv N P`, open it with `iinv` under `|={⊤}=>` and close it; an invariant whose body holds
another invariant, the ranks found by instance search; two invariants in disjoint namespaces
opened together; a closed soundness statement. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Mask
namespace Test
open Iris Iris.BI Iris.ProofMode Iris.Std

/-- No application labels. -/
abbrev U₀ : Type → Type := fun _ => PEmpty

variable {B : Type} [UCMRA B]

/-- The empty interpretation. -/
def D₀ : (r : Nat) → U₀ (Carrier B U₀ r) → IProp Nat B U₀ := fun _ u => nomatch u

instance : Stratified (D₀ (B := B)) := ⟨fun _ u => nomatch u⟩

/-- The names of `N.@2` are outside those of `N.@1`. -/
theorem ndot_subset_diff (N : Namespace) : (↑(N.@2) : CoPset) ⊆ ⊤ \ ↑(N.@1) :=
  fun _ hp => CoPset.in_diff.2 ⟨CoPset.mem_full, fun h =>
    ndot_ne_disjoint N (show (1 : Nat) ≠ 2 by decide) _ ⟨h, hp⟩⟩

/-- The names of `N.@1` are outside those of `N.@2`. -/
theorem ndot_subset_diff' (N : Namespace) : (↑(N.@1) : CoPset) ⊆ ⊤ \ ↑(N.@2) :=
  fun _ hp => CoPset.in_diff.2 ⟨CoPset.mem_full, fun h =>
    ndot_ne_disjoint N (show (1 : Nat) ≠ 2 by decide) _ ⟨hp, h⟩⟩

/-! ## Any interpretation -/

/-- Open with `iinv`, use the body, close, at any invariant state. -/
example [InvGS Nat B U₀] (N : Namespace) (P Q : IProp Nat B U₀) [HasRank P 1] :
    inv N P ∗ (P -∗ P ∗ Q) ⊢ |={⊤}=> Q := by
  have hN : (↑N : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  iintro ⟨#Hinv, Huse⟩
  iinv Hinv with HP Hclose
  icases Huse $$ HP with ⟨HP, HQ⟩
  imod Hclose $$ HP
  imodintro
  iexact HQ

/-! ## The empty interpretation -/

section empty

local instance G₀ : InvGS Nat B U₀ := ⟨D₀, inferInstance⟩

/-- Allocate, open with `iinv`, use the body, close. -/
example (N : Namespace) (P Q : IProp Nat B U₀) [HasRank P 1] :
    P ∗ (P -∗ P ∗ Q) ⊢ |={⊤}=> Q := by
  have hN : (↑N : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  iintro ⟨HP, Huse⟩
  imod inv_alloc N ⊤ P $$ HP with #Hinv
  iinv Hinv with HP Hclose
  icases Huse $$ HP with ⟨HP, HQ⟩
  imod Hclose $$ HP
  imodintro
  iexact HQ

/-- Nested invariants: the body of the outer invariant holds the handle of the inner one. The
rank of the outer body `inv (N.@1) P ∗ Q` is found by instance search. -/
example (N : Namespace) (P Q R : IProp Nat B U₀) [HasRank P 1] [HasRank Q 1] :
    P ∗ Q ∗ (P -∗ P ∗ R) ⊢ |={⊤}=> R := by
  have h₂ : (↑(N.@2) : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  have h₁ := ndot_subset_diff' N
  iintro ⟨HP, HQ, Huse⟩
  imod inv_alloc (N.@1) ⊤ P $$ HP with #Hinner
  imod inv_alloc (N.@2) ⊤ iprop(inv (N.@1) P ∗ Q) $$ [HQ] with #Houter
  · isplitr
    · iexact Hinner
    · iexact HQ
  iinv Houter with ⟨#Hinner', HQ⟩ Hclose
  iinv Hinner' with HP Hclose'
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [HQ]
  · isplitr
    · iexact Hinner'
    · iexact HQ
  imodintro
  iexact HR

/-- Two invariants in disjoint namespaces, open together. -/
example (N : Namespace) (P₁ P₂ Q : IProp Nat B U₀) [HasRank P₁ 1] [HasRank P₂ 2] :
    inv (N.@1) P₁ ∗ inv (N.@2) P₂ ∗ (P₁ ∗ P₂ -∗ P₁ ∗ P₂ ∗ Q) ⊢ |={⊤}=> Q := by
  have h₁ : (↑(N.@1) : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  have h₂ := ndot_subset_diff N
  iintro ⟨#H₁, #H₂, Huse⟩
  iinv H₁ with HP₁ Hclose₁
  iinv H₂ with HP₂ Hclose₂
  icases Huse $$ [HP₁ HP₂] with ⟨HP₁, HP₂, HQ⟩
  · isplitl [HP₁]
    · iexact HP₁
    · iexact HP₂
  imod Hclose₂ $$ HP₂
  imod Hclose₁ $$ HP₁
  imodintro
  iexact HQ

/-- Closed soundness: a pure fact stored in an invariant, opened under the update. -/
example {b : B} (hb : ✓ b) (N : Namespace) (φ : Prop) (hφ : φ) : φ := by
  refine fupd_soundness (I := Nat) (U := U₀) hb ?_
  have hN : (↑N : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  iintro -
  imod inv_alloc N ⊤ iprop(⌜φ⌝) $$ [] with #Hinv
  · ipureintro; exact hφ
  iinv Hinv with %h Hclose
  imod Hclose $$ []
  · ipureintro; exact h
  imodintro
  ipureintro
  exact h

end empty

end Test
end Mask
end NoStepIndex

end
