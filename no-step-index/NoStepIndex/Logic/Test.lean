/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Logic.Own
public import Iris.ProofMode

/-! # Proof-mode checks for `Pred M`

A handful of entailments of `Pred M` proved with the Iris proof-mode tactics, to check that the
proof mode works on the instances of `NoStepIndex/Logic/Instance.lean` and
`NoStepIndex/Logic/Own.lean`. Nothing here is used elsewhere. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

variable {M : Type _} [UORA M]

/-- Introduction, splitting a separating conjunction and applying a wand. -/
example (P Q R : Pred M) : (P -∗ Q) ∗ P ∗ R ⊢ Q ∗ R := by
  iintro ⟨HPQ, HP, HR⟩
  isplitl [HPQ HP]
  · iapply HPQ
    iexact HP
  · iexact HR

/-- Eliminating a basic update in the hypotheses. -/
example (P Q : Pred M) : (|==> P) ∗ (P -∗ |==> Q) ⊢ |==> Q := by
  iintro ⟨HP, HPQ⟩
  imod HP
  iapply HPQ
  iexact HP

/-- Several basic updates, eliminated through a pattern, and introduced. -/
example (P Q : Pred M) : (|==> P) ∗ (|==> Q) ⊢ |==> (Q ∗ P) := by
  iintro ⟨>HP, >HQ⟩
  imodintro
  isplitl [HQ]
  · iexact HQ
  · iexact HP

/-- Introducing a pure proposition. -/
example (φ : Prop) (h : φ) (P : Pred M) : P ⊢ P ∗ ⌜φ⌝ := by
  iintro HP
  isplitl [HP]
  · iexact HP
  · ipureintro
    exact h

/-- A pure fact read off ownership (which `ihave` keeps). -/
example (a : M) (P Q : Pred M) (h : ✓ a → P ⊢ Q) : ownM a ∗ P ⊢ ownM a ∗ Q := by
  iintro ⟨Ha, HP⟩
  ihave %hv := ownM_valid a $$ Ha
  isplitl [Ha]
  · iexact Ha
  · iapply h hv
    iexact HP

/-- Ownership of a composition, split with `ownM_op`. -/
example (a b : M) : ownM (a • b) ⊢ ownM b ∗ ownM a := by
  iintro H
  ihave ⟨Ha, Hb⟩ := (ownM_op a b).1 $$ H
  isplitl [Hb]
  · iexact Hb
  · iexact Ha

/-- A frame-preserving update, applied under the basic update. -/
example {x y : M} (hup : x ~~> y) (P : Pred M) : ownM x ∗ P ⊢ |==> (P ∗ ownM y) := by
  iintro ⟨Hx, HP⟩
  ihave Hy := bupd_ownM_update hup $$ Hx
  imod Hy
  imodintro
  isplitl [HP]
  · iexact HP
  · iexact Hy

/-- The core of an owned resource is persistent, and so can be used twice. -/
example [IncOrd M] (a : M) : ownM a ⊢ ownM a ∗ ownM (core a) ∗ ownM (core a) := by
  iintro Ha
  ihave #Hc := persistently_ownM_core a $$ Ha
  isplitl [Ha]
  · iexact Ha
  · isplitl []
    · iexact Hc
    · iexact Hc

/-- A persistent ownership introduced into the intuitionistic context and duplicated. -/
example [IncOrd M] (a : M) : ownM (core a) ⊢ ownM (core a) ∗ ownM (core a) := by
  iintro #Hc
  isplitl []
  · iexact Hc
  · iexact Hc

end NoStepIndex
