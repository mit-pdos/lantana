/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Prelude

/-! # Traces and trace properties

Traces `Trace C` over an arbitrary type `C` of configurations, and the trace properties
`TrProp C`, predicates on traces read at the current position: the atoms, the connectives of
linear temporal logic with their notations, entailment `R ⊆ S`, and the fixpoints.
See `docs/temporal.md`, §1.
-/

@[expose] public section

namespace Lantana

/-- A trace: a position in an infinite sequence of configurations. -/
structure Trace (C : Type) where
  /-- The current position. -/
  pos : Nat
  /-- The configurations, at every position. -/
  seq : Nat → C

namespace Trace

variable {C : Type}

/-- The trace one position later. -/
def next (τ : Trace C) : Trace C := { τ with pos := τ.pos + 1 }

/-- The current configuration. -/
def now (τ : Trace C) : C := τ.seq τ.pos

@[simp] theorem next_pos (τ : Trace C) : τ.next.pos = τ.pos + 1 := rfl
@[simp] theorem next_seq (τ : Trace C) : τ.next.seq = τ.seq := rfl
@[simp] theorem now_next (τ : Trace C) : τ.next.now = τ.seq (τ.pos + 1) := rfl
@[simp] theorem pos_set_pos (τ : Trace C) (m : Nat) :
    ({ τ with pos := m } : Trace C).pos = m := rfl
@[simp] theorem seq_set_pos (τ : Trace C) (m : Nat) :
    ({ τ with pos := m } : Trace C).seq = τ.seq := rfl
theorem next_eq_set_pos (τ : Trace C) :
    τ.next = { τ with pos := τ.pos + 1 } := rfl

/-! ## The image of a trace -/

section Map
variable {D : Type} (f : C → D) (τ : Trace C)

/-- The trace of the images of `τ`'s configurations under `f`. -/
def map : Trace D := ⟨τ.pos, fun n => f (τ.seq n)⟩

@[simp] theorem map_pos : (τ.map f).pos = τ.pos := rfl
@[simp] theorem map_seq (n : Nat) : (τ.map f).seq n = f (τ.seq n) := rfl
@[simp] theorem map_now : (τ.map f).now = f τ.now := rfl
@[simp] theorem map_next : (τ.map f).next = τ.next.map f := rfl

end Map

end Trace

/-- An atomic proposition: a predicate on one configuration. -/
abbrev AProp (C : Type) := C → Prop

/-- A trace property: a predicate on traces, read at the current position. -/
abbrev TrProp (C : Type) := Trace C → Prop

namespace TrProp

variable {C : Type}

/-- The atomic proposition `P` at the current configuration. -/
def atomic (P : AProp C) : TrProp C := fun τ => P τ.now

def pure (p : Prop) : TrProp C := fun _ => p

def and (P Q : TrProp C) : TrProp C := fun τ => P τ ∧ Q τ

def or (P Q : TrProp C) : TrProp C := fun τ => P τ ∨ Q τ

def imp (P Q : TrProp C) : TrProp C := fun τ => P τ → Q τ

def «forall» {A : Sort _} (P : A → TrProp C) : TrProp C := fun τ => ∀ a, P a τ

def «exists» {A : Sort _} (P : A → TrProp C) : TrProp C := fun τ => ∃ a, P a τ

/-- `□ₜ P`: `P` holds at every position from the current one on. -/
def always (P : TrProp C) : TrProp C :=
  fun τ => ∀ m, τ.pos ≤ m → P { τ with pos := m }

/-- `P Uₜ Q` (strong until): `Q` holds at some position from the current one on, and `P` at every
position before it. -/
def strongUntil (P Q : TrProp C) : TrProp C :=
  fun τ => ∃ m, τ.pos ≤ m ∧ Q { τ with pos := m } ∧ ∀ l, τ.pos ≤ l → l < m → P { τ with pos := l }

/-- `◇ₜ Q`: `Q` holds at some position from the current one on. -/
def eventually (Q : TrProp C) : TrProp C := strongUntil (pure True) Q

/-- `○ₜ P`: `P` holds at the next position. -/
def next (P : TrProp C) : TrProp C := fun τ => P τ.next

/-- The relation `R` between the current configuration and the next one. -/
def step (R : C → C → Prop) : TrProp C := fun τ => R τ.now τ.next.now

/-- A fact about the current position. -/
def atPos (f : Nat → Prop) : TrProp C := fun τ => f τ.pos

/-- The trace property `P` read along the run of `τ`, as a predicate on positions. -/
def Along (P : TrProp C) (τ : Trace C) (n : Nat) : Prop := P { τ with pos := n }

/-! ## Notations -/

scoped notation:max "⌜" p "⌝ₜ" => TrProp.pure p
scoped infixr:35 " ∧ₜ " => TrProp.and
scoped infixr:30 " ∨ₜ " => TrProp.or
scoped infixr:25 " →ₜ " => TrProp.imp
scoped notation:max "□ₜ " P:40 => TrProp.always P
scoped notation:max "◇ₜ " P:40 => TrProp.eventually P
scoped notation:max "○ₜ " P:40 => TrProp.next P
scoped infixr:40 " Uₜ " => TrProp.strongUntil

open Lean in
/-- `∀ₜ x y, P`: the trace-level universal quantifier. -/
scoped syntax "∀ₜ " explicitBinders ", " term : term
open Lean in
/-- `∃ₜ x y, P`: the trace-level existential quantifier. -/
scoped syntax "∃ₜ " explicitBinders ", " term : term

open Lean in
scoped macro_rules
  | `(∀ₜ $xs, $b) => Lean.expandExplicitBinders ``TrProp.forall xs b
  | `(∃ₜ $xs, $b) => Lean.expandExplicitBinders ``TrProp.exists xs b

/-- Negation. -/
def not (P : TrProp C) : TrProp C := P →ₜ ⌜False⌝ₜ

scoped notation:max "¬ₜ " P:40 => TrProp.not P

/-- Trace entailment `R ⊆ S`: the validity of `R →ₜ S`. -/
protected def Subset (R S : TrProp C) : Prop := ∀ τ, R τ → S τ

instance : HasSubset (TrProp C) := ⟨TrProp.Subset⟩

theorem subset_iff_imp (R S : TrProp C) : R ⊆ S ↔ ∀ τ, (R →ₜ S) τ := Iff.rfl

/-! ## Fixpoints (Knaster–Tarski at `Prop`) -/

/-- A monotone trace functor. -/
def Mono (Φ : TrProp C → TrProp C) : Prop :=
  ∀ R R', R ⊆ R' → Φ R ⊆ Φ R'

/-- The greatest fixpoint: the union of the post-fixpoints. -/
def gfp (Φ : TrProp C → TrProp C) : TrProp C :=
  fun τ => ∃ R, (∀ τ', R τ' → Φ R τ') ∧ R τ

/-- The least fixpoint: the intersection of the pre-fixpoints. -/
def lfp (Φ : TrProp C → TrProp C) : TrProp C :=
  fun τ => ∀ R, (∀ τ', Φ R τ' → R τ') → R τ

end TrProp
end Lantana
