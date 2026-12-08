/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.BI

/-! # Upward-closed predicates without step-indices

`Pred M` is the index-free analogue of Iris-Lean's uniform predicates `UPred M`
(`Iris/Algebra/UPred.lean`, `Iris/Instances/UPred/Instance.lean`): a predicate on the valid
elements of a unital ordered resource algebra `M`, closed upwards in the (non-indexed) order
`≼ₒ`. Validity is the non-indexed `✓` throughout.

Rather than a predicate on a subtype of valid elements, a `Pred M` is a predicate `holds` on all
of `M` that holds only at valid elements (`holds_valid`). This keeps statements in the model free
of dependent validity proofs.

This file defines the connectives, the basic update and ownership, the `BIBase` and `BUpd`
instances, and one characterization lemma per connective (`Pred.pure_holds`,
`Pred.sep_holds`, ...). Later files reason in the model only through these lemmas. The laws of
the logic are in `NoStepIndex/Logic/Instance.lean` and `NoStepIndex/Logic/Own.lean`.

The later modality is interpreted as `True` (as in `Iris/Instances/Classical/Instance.lean`,
Rocq: `bi_later_mixin_True`). In a logic without step-indices, `▷ P := P` would make the law
`later_false_impl_sExists` of the `BI` interface false. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA

/-- Equal elements are related by the (reflexive) order of a unital algebra. -/
theorem ord_of_eq {M : Type _} [UORA M] {a b : M} (h : a = b) : a ≼ₒ b := h ▸ ord_refl a

/-- Upward-closed predicates on the valid elements of `M`. -/
structure Pred (M : Type _) [UORA M] where
  /-- The predicate itself. -/
  holds : M → Prop
  /-- A predicate holds only at valid elements. -/
  holds_valid {x : M} : holds x → ✓ x
  /-- A predicate is closed upwards, among the valid elements, in the order `≼ₒ`. -/
  mono {x y : M} : holds x → x ≼ₒ y → ✓ y → holds y

namespace Pred

variable {M : Type _} [UORA M]

/-- Two predicates are equal if they hold at the same elements. -/
@[ext]
theorem ext {P Q : Pred M} (h : ∀ x, P.holds x ↔ Q.holds x) : P = Q := by
  cases P; cases Q
  congr
  funext x
  exact propext (h x)

/-! ## The connectives -/

/-- Entailment: `P` entails `Q` if `Q` holds wherever `P` does. -/
protected def Entails (P Q : Pred M) : Prop := ∀ x, P.holds x → Q.holds x

/-- The embedding of a proposition. -/
protected def pure (φ : Prop) : Pred M where
  holds x := φ ∧ ✓ x
  holds_valid h := h.2
  mono h _ hy := ⟨h.1, hy⟩

/-- Conjunction. -/
protected def and (P Q : Pred M) : Pred M where
  holds x := P.holds x ∧ Q.holds x
  holds_valid h := P.holds_valid h.1
  mono h hxy hy := ⟨P.mono h.1 hxy hy, Q.mono h.2 hxy hy⟩

/-- Disjunction. -/
protected def or (P Q : Pred M) : Pred M where
  holds x := P.holds x ∨ Q.holds x
  holds_valid
    | .inl h => P.holds_valid h
    | .inr h => Q.holds_valid h
  mono
    | .inl h, hxy, hy => .inl (P.mono h hxy hy)
    | .inr h, hxy, hy => .inr (Q.mono h hxy hy)

/-- Implication: at every element above `x`, `P` implies `Q`. (The elements above `x` at which
`P` holds are valid, so they range over valid elements.) -/
protected def imp (P Q : Pred M) : Pred M where
  holds x := ✓ x ∧ ∀ y, x ≼ₒ y → P.holds y → Q.holds y
  holds_valid h := h.1
  mono h hxy hy := ⟨hy, fun z hyz hP => h.2 z (ord_trans hxy hyz) hP⟩

/-- Universal quantification over a set of predicates. -/
protected def sForall (Ψ : Pred M → Prop) : Pred M where
  holds x := ✓ x ∧ ∀ p, Ψ p → p.holds x
  holds_valid h := h.1
  mono h hxy hy := ⟨hy, fun p hp => p.mono (h.2 p hp) hxy hy⟩

/-- Existential quantification over a set of predicates. -/
protected def sExists (Ψ : Pred M → Prop) : Pred M where
  holds x := ∃ p, Ψ p ∧ p.holds x
  holds_valid := fun ⟨p, _, h⟩ => p.holds_valid h
  mono := fun ⟨p, hp, h⟩ hxy hy => ⟨p, hp, p.mono h hxy hy⟩

/-- Separating conjunction: a composition below `x` of a part satisfying `P` and a part
satisfying `Q`. -/
protected def sep (P Q : Pred M) : Pred M where
  holds x := ✓ x ∧ ∃ x1 x2 : M, x1 • x2 ≼ₒ x ∧ P.holds x1 ∧ Q.holds x2
  holds_valid h := h.1
  mono := fun ⟨_, x1, x2, h, h1, h2⟩ hxy hy => ⟨hy, x1, x2, ord_trans h hxy, h1, h2⟩

/-- Separating implication: any valid composition of `x` with an element satisfying `P`
satisfies `Q`. -/
protected def wand (P Q : Pred M) : Pred M where
  holds x := ✓ x ∧ ∀ y, ✓ (x • y) → P.holds y → Q.holds (x • y)
  holds_valid h := h.1
  mono h hxy hy := ⟨hy, fun z hz hP =>
    Q.mono (h.2 z (valid_of_ord (op_mono_left_ord z hxy) hz) hP) (op_mono_left_ord z hxy) hz⟩

/-- The persistence modality: `P` holds at the core. -/
protected def persistently (P : Pred M) : Pred M where
  holds x := ✓ x ∧ P.holds (core x)
  holds_valid h := h.1
  mono h hxy hy := ⟨hy, P.mono h.2 (core_mono_ord hxy) (valid_core hy)⟩

/-- The later modality is `True`: the logic has no step-indices. -/
protected def later (_ : Pred M) : Pred M := Pred.pure True

/-- Ownership of a resource: the element is above `a`. -/
def ownM (a : M) : Pred M where
  holds x := ✓ x ∧ a ≼ₒ x
  holds_valid h := h.1
  mono h hxy hy := ⟨hy, ord_trans h.2 hxy⟩

/-- The unit of separating conjunction: ownership of the unit. -/
protected def emp : Pred M := ownM unit

/-- The basic update: for every frame `f` compatible with `x`, some `x'` compatible with `f`
satisfies `P`. -/
protected def bupd (P : Pred M) : Pred M where
  holds x := ✓ x ∧ ∀ f, ✓ (x • f) → ∃ x', ✓ (x' • f) ∧ P.holds x'
  holds_valid h := h.1
  mono h hxy hy := ⟨hy, fun f hf => h.2 f (valid_of_ord (op_mono_left_ord f hxy) hf)⟩

end Pred

/-! ## The instances of the interfaces -/

instance {M : Type _} [UORA M] : BIBase (Pred M) where
  Entails := Pred.Entails
  emp := Pred.emp
  pure := Pred.pure
  and := Pred.and
  or := Pred.or
  imp := Pred.imp
  sForall := Pred.sForall
  sExists := Pred.sExists
  sep := Pred.sep
  wand := Pred.wand
  persistently := Pred.persistently
  later := Pred.later

instance {M : Type _} [UORA M] : BUpd (Pred M) := ⟨Pred.bupd⟩

/-! ## Characterization of the connectives -/

namespace Pred

variable {M : Type _} [UORA M]

/-- Entailment in the model. -/
theorem entails_iff {P Q : Pred M} : (P ⊢ Q) ↔ ∀ x, P.holds x → Q.holds x := .rfl

/-- Bi-entailment in the model. -/
theorem bientails_iff {P Q : Pred M} : (P ⊣⊢ Q) ↔ ∀ x, P.holds x ↔ Q.holds x :=
  ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

/-- The pure embedding `⌜φ⌝` holds at the valid elements, if `φ` holds. -/
theorem pure_holds {φ : Prop} {x : M} : (iprop(⌜φ⌝) : Pred M).holds x ↔ φ ∧ ✓ x := .rfl

/-- `True` holds at the valid elements. -/
theorem true_holds {x : M} : (iprop(True) : Pred M).holds x ↔ ✓ x :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- `False` holds nowhere. -/
theorem false_holds {x : M} : ¬ (iprop(False) : Pred M).holds x := fun h => h.1

/-- `ownM a` holds at the valid elements above `a`. -/
theorem ownM_holds {a x : M} : (ownM a).holds x ↔ ✓ x ∧ a ≼ₒ x := .rfl

/-- `emp` holds at the valid elements above the unit. -/
theorem emp_holds {x : M} : (iprop(emp) : Pred M).holds x ↔ ✓ x ∧ unit ≼ₒ x := .rfl

/-- Conjunction in the model. -/
theorem and_holds {P Q : Pred M} {x : M} :
    (iprop(P ∧ Q) : Pred M).holds x ↔ P.holds x ∧ Q.holds x := .rfl

/-- Disjunction in the model. -/
theorem or_holds {P Q : Pred M} {x : M} :
    (iprop(P ∨ Q) : Pred M).holds x ↔ P.holds x ∨ Q.holds x := .rfl

/-- Implication in the model: `P → Q` holds at a valid `x` if `P` implies `Q` above `x`. -/
theorem imp_holds {P Q : Pred M} {x : M} :
    (iprop(P → Q) : Pred M).holds x ↔ ✓ x ∧ ∀ y, x ≼ₒ y → P.holds y → Q.holds y := .rfl

/-- Universal quantification over a set of predicates, in the model. -/
theorem sForall_holds {Ψ : Pred M → Prop} {x : M} :
    (sForall Ψ : Pred M).holds x ↔ ✓ x ∧ ∀ p, Ψ p → p.holds x := .rfl

/-- Existential quantification over a set of predicates, in the model. -/
theorem sExists_holds {Ψ : Pred M → Prop} {x : M} :
    (sExists Ψ : Pred M).holds x ↔ ∃ p, Ψ p ∧ p.holds x := .rfl

/-- Universal quantification over a type, in the model. -/
theorem forall_holds {α : Sort _} {Ψ : α → Pred M} {x : M} :
    (iprop(∀ a, Ψ a) : Pred M).holds x ↔ ✓ x ∧ ∀ a, (Ψ a).holds x :=
  ⟨fun ⟨hx, h⟩ => ⟨hx, fun a => h _ ⟨a, rfl⟩⟩,
   fun ⟨hx, h⟩ => ⟨hx, fun _ ⟨a, ha⟩ => by subst ha; exact h a⟩⟩

/-- Existential quantification over a type, in the model. -/
theorem exists_holds {α : Sort _} {Ψ : α → Pred M} {x : M} :
    (iprop(∃ a, Ψ a) : Pred M).holds x ↔ ∃ a, (Ψ a).holds x :=
  ⟨fun ⟨_, ⟨a, ha⟩, h⟩ => ⟨a, by subst ha; exact h⟩, fun ⟨a, h⟩ => ⟨_, ⟨a, rfl⟩, h⟩⟩

/-- Separating conjunction in the model. -/
theorem sep_holds {P Q : Pred M} {x : M} :
    (iprop(P ∗ Q) : Pred M).holds x ↔
      ✓ x ∧ ∃ x1 x2 : M, x1 • x2 ≼ₒ x ∧ P.holds x1 ∧ Q.holds x2 := .rfl

/-- Separating implication in the model. -/
theorem wand_holds {P Q : Pred M} {x : M} :
    (iprop(P -∗ Q) : Pred M).holds x ↔
      ✓ x ∧ ∀ y, ✓ (x • y) → P.holds y → Q.holds (x • y) := .rfl

/-- The persistence modality in the model: `P` holds at the core. -/
theorem persistently_holds {P : Pred M} {x : M} :
    (iprop(<pers> P) : Pred M).holds x ↔ ✓ x ∧ P.holds (core x) := .rfl

/-- The affinity modality in the model. -/
theorem affinely_holds {P : Pred M} {x : M} :
    (iprop(<affine> P) : Pred M).holds x ↔ unit ≼ₒ x ∧ P.holds x :=
  ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨P.holds_valid h.2, h.1⟩, h.2⟩⟩

/-- The intuitionistic modality in the model. -/
theorem intuitionistically_holds {P : Pred M} {x : M} :
    (iprop(□ P) : Pred M).holds x ↔ ✓ x ∧ unit ≼ₒ x ∧ P.holds (core x) :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩

/-- The later modality is `True`. -/
theorem later_holds {P : Pred M} {x : M} : (iprop(▷ P) : Pred M).holds x ↔ ✓ x :=
  true_holds

/-- The basic update in the model: every frame compatible with `x` is compatible with some
element satisfying `P`. -/
theorem bupd_holds {P : Pred M} {x : M} :
    (iprop(|==> P) : Pred M).holds x ↔
      ✓ x ∧ ∀ f, ✓ (x • f) → ∃ x', ✓ (x' • f) ∧ P.holds x' := .rfl

end Pred

end NoStepIndex
