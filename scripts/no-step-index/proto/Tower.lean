/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lantana.Prelude.Ordinal

/-! # Prototype: one public proposition type over a tower indexed by any well-founded order

A study for `docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`; not part of the
library. Check it, after `lake build`, with

    lake env lean scripts/no-step-index/proto/Tower.lean

The question: can the tower of the note (worlds `H_r`, carriers `A_r = Pred (H_r)`) be built in
Lean over an arbitrary well-founded rank type, so that users write propositions at ONE type and a
rank is a semantic property of a proposition (`Fits`), never part of its type?

* `Tower`: the construction over any well-founded order. The recursion on ranks is one
  definition (`Carrier`, by `WellFounded.fix`), sealed behind `toPred` and `ofPred`.
* `Demo`: the same at Lantana's layers `Ordinal.{0}`, where `inv i P` takes no rank: instance
  search finds it. Nested invariants, and the family `C 0 = True`, `C (n+1) = inv (C n)` of the
  note stored at rank `ω`.

Simplifications: predicates are plain (upward closure is left out), and a registry is
`Nat → Option X`, slot `i` holding an agreed value, in place of the authoritative map. The
separation-logic connectives are not needed for the question; they are checked for one step of
the tower in `LiftCheck.lean`. -/

universe u

noncomputable section
open Classical

namespace Tower

variable {I : Type u} (lt : I → I → Prop) (wf : WellFounded lt) (B : Type u)

/-- The registry of one rank, over the carrier `X` of that rank. -/
def Reg (X : Type u) : Type u := Nat → Option X

/-- The world strictly below `r`, given the carriers of the ranks below `r`. -/
def Below (r : I) (A : (s : I) → lt s r → Type u) : Type u :=
  B × ((s : I) → (h : lt s r) → Reg (A s h))

/-- The carrier of rank `r`: the predicates on the world below `r`.  This is the only definition
by recursion on ranks, and nothing outside this section unfolds it. -/
def Carrier : I → Type u :=
  wf.fix (C := fun _ => Type u) fun r A => Below lt B r A → Prop

/-- The world below `r`. -/
def Hlt (r : I) : Type u := Below lt B r fun s _ => Carrier lt wf B s

theorem Carrier_eq (r : I) : Carrier lt wf B r = (Hlt lt wf B r → Prop) :=
  wf.fix_eq _ r

variable {lt wf B}

/-- The sealed isomorphism between a carrier and the predicates it stands for. -/
def toPred {r : I} (q : Carrier lt wf B r) : Hlt lt wf B r → Prop := cast (Carrier_eq lt wf B r) q

def ofPred {r : I} (p : Hlt lt wf B r → Prop) : Carrier lt wf B r :=
  cast (Carrier_eq lt wf B r).symm p

theorem toPred_ofPred {r : I} (p : Hlt lt wf B r → Prop) : toPred (ofPred p) = p := by
  simp [toPred, ofPred]

theorem ofPred_toPred {r : I} (q : Carrier lt wf B r) : ofPred (toPred q) = q := by
  simp [toPred, ofPred]

variable (lt wf B)

/-- The full world: every rank has its registry. -/
def World : Type u := B × ((r : I) → Reg (Carrier lt wf B r))

/-- THE public type of propositions.  It has no rank in it. -/
abbrev IProp : Type u := World lt wf B → Prop

variable {lt wf B}

/-- Forget the registries of the ranks that are not below `r`. -/
def proj (r : I) (w : World lt wf B) : Hlt lt wf B r := (w.1, fun s _ => w.2 s)

/-- Fill the registries of the ranks that are not below `r` with units. -/
def sect (r : I) (h : Hlt lt wf B r) : World lt wf B :=
  (h.1, fun s => if hs : lt s r then h.2 s hs else fun _ => none)

theorem proj_sect (r : I) (h : Hlt lt wf B r) : proj r (sect r h) = h := by
  obtain ⟨b, f⟩ := h
  simp only [proj, sect]
  congr 1
  funext s hs
  simp [hs]

/-- The storage test: `P` only reads the ranks below `r`. -/
def Fits (r : I) (P : IProp lt wf B) : Prop :=
  ∀ w w', proj r w = proj r w' → (P w ↔ P w')

/-- What registry `r` stores for `P`: computed from `P`, no choice, no formula inspection. -/
def repr (r : I) (P : IProp lt wf B) : Carrier lt wf B r := ofPred fun h => P (sect r h)

/-- Reading the stored value back gives `P` itself, for a `P` that fits. -/
theorem toPred_repr {r : I} {P : IProp lt wf B} (hP : Fits r P) (w : World lt wf B) :
    toPred (repr r P) (proj r w) ↔ P w := by
  rw [repr, toPred_ofPred]
  exact hP _ _ (proj_sect r (proj r w))

/-- The handle of slot `i` of registry `r`, for a proposition of the public type. -/
def Handle (r : I) (i : Nat) (P : IProp lt wf B) : IProp lt wf B :=
  fun w => w.2 r i = some (repr r P)

/-- Agreement at the public type: two handles of one slot name equivalent propositions. -/
theorem handle_agree {r : I} {i : Nat} {P Q : IProp lt wf B} (hP : Fits r P) (hQ : Fits r Q)
    {w : World lt wf B} (h₁ : Handle r i P w) (h₂ : Handle r i Q w) : ∀ w', P w' ↔ Q w' := by
  intro w'
  have e : repr r P = repr r Q := Option.some.inj (h₁.symm.trans h₂)
  rw [← toPred_repr hP w', ← toPred_repr hQ w', e]

/-- A handle of rank `r` is storable at every rank above `r`. -/
theorem handle_fits {r r' : I} (h : lt r r') (i : Nat) (P : IProp lt wf B) :
    Fits r' (Handle r i P) := by
  intro w w' e
  have : w.2 r = w'.2 r := congrFun (congrFun (congrArg Prod.snd e) r) h
  simp [Handle, this]

/-- Bounds only go up. -/
theorem Fits.mono {r r' : I} (hle : ∀ s, lt s r → lt s r') {P : IProp lt wf B} (hP : Fits r P) :
    Fits r' P := by
  intro w w' e
  refine hP w w' ?_
  have e₁ : (proj r' w).1 = (proj r' w').1 := congrArg Prod.fst e
  have e₂ : ∀ s, lt s r → w.2 s = w'.2 s := fun s hs =>
    congrFun (congrFun (congrArg Prod.snd e) s) (hle s hs)
  show ((w.1, fun s _ => w.2 s) : Hlt lt wf B r) = (w'.1, fun s _ => w'.2 s)
  have e₁' : w.1 = w'.1 := e₁
  rw [e₁']
  congr 1
  funext s hs
  exact e₂ s hs

/-- The connectives keep a common bound; shown for the ones that need no resource algebra. -/
theorem Fits.and {r : I} {P Q : IProp lt wf B} (hP : Fits r P) (hQ : Fits r Q) :
    Fits r fun w => P w ∧ Q w :=
  fun w w' e => and_congr (hP w w' e) (hQ w w' e)

theorem Fits.imp {r : I} {P Q : IProp lt wf B} (hP : Fits r P) (hQ : Fits r Q) :
    Fits r fun w => P w → Q w :=
  fun w w' e => imp_congr (hP w w' e) (hQ w w' e)

theorem Fits.exists {r : I} {X : Sort _} {P : X → IProp lt wf B} (hP : ∀ x, Fits r (P x)) :
    Fits r fun w => ∃ x, P x w :=
  fun w w' e => exists_congr fun x => hP x w w' e

theorem Fits.forall {r : I} {X : Sort _} {P : X → IProp lt wf B} (hP : ∀ x, Fits r (P x)) :
    Fits r fun w => ∀ x, P x w :=
  fun w w' e => forall_congr' fun x => hP x w w' e

/-- A proposition about the base only fits everywhere. -/
theorem Fits.base (r : I) (φ : B → Prop) : Fits r fun w : World lt wf B => φ w.1 :=
  fun w w' e => by
    have h : (proj r w).1 = (proj r w').1 := congrArg Prod.fst e
    have h' : w.1 = w'.1 := h
    show φ w.1 ↔ φ w'.1
    rw [h']

/-- Quantifying over ALL propositions of the public type is an ordinary proposition. -/
example : IProp lt wf B := fun w => ∀ P : IProp lt wf B, P w → P w

end Tower

#print axioms Tower.toPred_repr
#print axioms Tower.handle_agree
#print axioms Tower.handle_fits
#print axioms Tower.Fits.mono

/-! ## The same tower at Lantana's own ordinals, with the rank found by instance search -/

noncomputable section
open Tower Ordinals Ordinals.Ordinal

namespace Demo

/-- The ranks are Lantana's layers: every ordinal of `Ordinal.{0}`. -/
abbrev Rk : Type 1 := Lantana.Layer

abbrev rlt : Rk → Rk → Prop := (· < ·)
theorem rwf : WellFounded rlt := Ordinals.Ordinal.lt_wf

/-- A base with one boolean of ordinary state. -/
abbrev Base : Type 1 := ULift Bool

/-- The public proposition type of the demo. No rank appears in it. -/
abbrev IProp : Type 1 := Tower.IProp rlt rwf Base

/-- A rank found by instance search: `r` is an output. -/
class HasRank (P : IProp) (r : outParam Rk) : Prop where
  fits : Fits r P

/-- Connectives of the demo, as constants so that instance search is syntax directed. -/
def pure' (φ : Bool → Prop) : IProp := fun w => φ w.1.down
def and' (P Q : IProp) : IProp := fun w => P w ∧ Q w
def ex' {X : Type} (P : X → IProp) : IProp := fun w => ∃ x, P x w

/-- An invariant handle: the user gives no rank; it is the rank found for the body. -/
def inv (i : Nat) (P : IProp) {r : Rk} [HasRank P r] : IProp := Handle r i P

theorem mono_of_le {r r' : Rk} (h : r ≤ r') : ∀ s, rlt s r → rlt s r' :=
  fun _ hs => Ordinals.Ordinal.lt_of_lt_of_le hs h

instance (φ : Bool → Prop) : HasRank (pure' φ) 0 :=
  ⟨Fits.base (lt := rlt) (wf := rwf) 0 fun b : Base => φ b.down⟩

instance {P Q : IProp} {r s : Rk} [hP : HasRank P r] [hQ : HasRank Q s] :
    HasRank (and' P Q) (max r s) :=
  ⟨Fits.and (hP.fits.mono (mono_of_le (Std.left_le_max)))
    (hQ.fits.mono (mono_of_le (Std.right_le_max)))⟩

instance {i : Nat} {P : IProp} {r : Rk} [HasRank P r] : HasRank (inv i P) (succ r) :=
  ⟨handle_fits (lt_succ r) i P⟩

/-- Nested invariants with no rank written anywhere. -/
abbrev nested : IProp :=
  inv 2 (and' (inv 1 (inv 0 (pure' fun b => b = true))) (pure' fun _ => True))

/-- What instance search found for it. -/
example : HasRank nested (succ (max (succ (succ 0)) 0)) := inferInstance

/-- Opening: two handles of one slot agree on the body, at the public type. -/
example (P Q : IProp) {r : Rk} [HasRank P r] [HasRank Q r] (w : World rlt rwf Base)
    (h₁ : inv 7 P w) (h₂ : inv 7 Q w) : ∀ w', P w' ↔ Q w' :=
  handle_agree (HasRank.fits) (HasRank.fits) h₁ h₂

/-! ### A limit rank: the family `C 0 = True`, `C (n+1) = inv (C n)` of the note -/

/-- `C n` with its rank `ofNat n`, built together. -/
def chain : (n : Nat) → { P : IProp // Fits (ofNat n : Rk) P }
  | 0 => ⟨pure' fun _ => True, Fits.base (lt := rlt) (wf := rwf) _ fun _ => True⟩
  | n + 1 =>
    ⟨Handle (ofNat n) 0 (chain n).1,
      handle_fits (ofNat_lt_ofNat_iff.mpr (Nat.lt_succ_self n)) 0 _⟩

/-- Every member of the family fits at `ω`, so their disjunction over all `n` does. -/
instance : HasRank (ex' fun n : Nat => (chain n).1) ω :=
  ⟨Fits.exists fun n =>
    (chain n).2.mono (mono_of_le (Ordinals.Ordinal.le_of_lt (ofNat_lt_omega n)))⟩

/-- It is stored at rank `ω`, and that handle has rank `ω + 1`, again with nothing written. -/
abbrev atOmega : IProp := inv 0 (ex' fun n : Nat => (chain n).1)

example : HasRank atOmega (succ ω) := inferInstance

end Demo

#print axioms Demo.nested
#print axioms Demo.atOmega
