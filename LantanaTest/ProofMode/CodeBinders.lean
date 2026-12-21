/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProofMode.CodeBinders
public import Lantana.Lib.Token
public import Lantana.Prelude.Ordinal
public import NoStepIndex.ProofMode.Codes

/-! # The binders of codes over data at Lantana's universes

At a level of Lantana's universes (`Level.{3, 2}`: ranks `Ordinal.{2}`, a base in `Type 2`) with
handles and the standard connectives, for data in `Type` (`Nat`), `Type 1` (`Layer`) and
`Type 2` (`Fuel`), with no universe written: the codes that `code(∃ x : τ, …)` and
`code(∀ x : τ, …)` give (the package's constants), how they print, nested binders of the three
kinds, the meaning of each (`Code.Means`), the codes of `∃` and `∀` whose body has a code and no
rank in the bound (`HasCode`), and an invariant over such a code allocated and opened. -/

@[expose] public noncomputable section

namespace LantanaTest.ProofMode.CodeBinders
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex Formula Lantana
open Ordinals (Ordinal)

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [Connectives L (Ty.El (Ops := TyOps.none.{2}))]
  [Component (GenMap TokenR) B] [Component (GenMap (Agree (DiscreteO Layer))) B]
  [Component (GenMap (Agree (DiscreteO Fuel))) B]

/-! ## Propositions over a layer and over fuel -/

/-- The layer named `γ` is `ℓ`. -/
def layerIs (γ : GName) (ℓ : Layer) : iProp B GF :=
  ownBaseNamed γ (toAgree (⟨ℓ⟩ : DiscreteO Layer))

/-- The fuel named `γ` is `μ`. -/
def fuelIs (γ : GName) (μ : Fuel) : iProp B GF :=
  ownBaseNamed γ (toAgree (⟨μ⟩ : DiscreteO Fuel))

instance (γ : GName) (ℓ : Layer) : HasRank (layerIs γ ℓ : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed (A := Agree (DiscreteO Layer)) γ _

instance (γ : GName) (μ : Fuel) : HasRank (fuelIs γ μ : iProp B GF) Rank.zero :=
  HasRank.ownBaseNamed (A := Agree (DiscreteO Fuel)) γ _

/-! ## The codes, with no universe written

Each binder is the package's constant at the universe of the base, `2`; over data in `Type` it
is the term that the package's own elaborator gives. -/

section Terms
variable (γ : GName) (p : Code L)

#guard_expr (code(∃ n : Nat, ⌜n = 0⌝ ∗ p) : Code L) =ₛ
  (Code.existsData fun n : Nat => Code.sep (Code.pure (n = 0)) p : Code L)
#guard_expr (code(∃ ℓ : Layer, layerIs γ ℓ ∗ p) : Code L) =ₛ
  (Code.existsData.{2} fun ℓ : Layer => Code.sep (Code.ofProp (L := L) (layerIs γ ℓ)) p : Code L)
#guard_expr (code(∃ μ : Fuel, fuelIs γ μ ∗ p) : Code L) =ₛ
  (Code.existsData.{2} fun μ : Fuel => Code.sep (Code.ofProp (L := L) (fuelIs γ μ)) p : Code L)
#guard_expr (code(∀ n : Nat, ⌜n = 0⌝ -∗ p) : Code L) =ₛ
  (Code.forallData fun n : Nat => Code.wand (Code.pure (n = 0)) p : Code L)
#guard_expr (code(∀ ℓ : Layer, layerIs γ ℓ -∗ p) : Code L) =ₛ
  (Code.forallData.{2} fun ℓ : Layer => Code.wand (Code.ofProp (L := L) (layerIs γ ℓ)) p : Code L)
#guard_expr (code(∀ μ : Fuel, fuelIs γ μ -∗ p) : Code L) =ₛ
  (Code.forallData.{2} fun μ : Fuel => Code.wand (Code.ofProp (L := L) (fuelIs γ μ)) p : Code L)
-- Several binders in one, and a binder with no type written.
#guard_expr (code(∃ ℓ ℓ' : Layer, ⌜ℓ ≤ ℓ'⌝) : Code L) =ₛ
  (Code.existsData.{2} fun ℓ : Layer => Code.existsData.{2} fun ℓ' : Layer =>
    Code.pure (ℓ ≤ ℓ') : Code L)
#guard_expr (code(∀ (μ : Fuel) (ℓ : Layer), fuelIs γ μ -∗ layerIs γ ℓ) : Code L) =ₛ
  (Code.forallData.{2} fun μ : Fuel => Code.forallData.{2} fun ℓ : Layer =>
    Code.wand (Code.ofProp (L := L) (fuelIs γ μ)) (Code.ofProp (L := L) (layerIs γ ℓ)) : Code L)
#guard_expr (code(∃ ℓ, layerIs γ ℓ) : Code L) =ₛ
  (Code.existsData.{2} fun ℓ : Layer => Code.ofProp (L := L) (layerIs γ ℓ) : Code L)
-- With no type of codes written, the universe is read off the code.
#guard_expr code(∃ ℓ : Layer, layerIs γ ℓ ∗ p) =ₛ
  (Code.existsData.{2} fun ℓ : Layer => Code.sep (Code.ofProp (L := L) (layerIs γ ℓ)) p : Code L)
-- A binder over a type code is the package's.
#guard_expr (code(∃ x : .carrier, Code.native (lift r x) (fits_lift r x)) : Code L) =ₛ
  (Code.exists .carrier fun x => Code.native (lift r x) (fits_lift r x) : Code L)

-- A code prints as it is written, the type of each binder shown.
/-- info: code(∃ ℓ : Layer, layerIs γ ℓ ∗ p) : Code L -/
#guard_msgs in
#check (code(∃ ℓ : Layer, layerIs γ ℓ ∗ p) : Code L)

/-- info: code(∀ (μ : Fuel) (ℓ : Layer), fuelIs γ μ -∗ layerIs γ ℓ) : Code L -/
#guard_msgs in
#check (code(∀ (μ : Fuel) (ℓ : Layer), fuelIs γ μ -∗ layerIs γ ℓ) : Code L)

-- A binder that the body does not use keeps its type.
/-- info: code(∃ _n : Nat, p) : Code L -/
#guard_msgs in
#check (code(∃ _n : Nat, p) : Code L)

end Terms

/-! ## Nested binders of the three kinds, and their meanings -/

section Meanings
variable (γ : GName)

/-- Fuel, a layer and a number under three binders of the three universes. -/
abbrev nested : Code L :=
  code(∀ μ : Fuel, ∃ ℓ : Layer, ∃ n : Nat, fuelIs γ μ -∗ layerIs γ ℓ ∗ ⌜n = 0⌝)

example : (nested (L := L) γ).Means fun _ =>
    iprop(∀ μ : Fuel, ∃ ℓ : Layer, ∃ n : Nat, fuelIs γ μ -∗ layerIs γ ℓ ∗ ⌜n = 0⌝) :=
  inferInstance

example : (code(∃ n : Nat, ⌜n = 0⌝) : Code L).Means fun _ => iprop(∃ n : Nat, ⌜n = 0⌝) :=
  inferInstance
example : (code(∃ ℓ : Layer, layerIs γ ℓ) : Code L).Means fun _ =>
    iprop(∃ ℓ : Layer, layerIs γ ℓ) :=
  inferInstance
example : (code(∃ μ : Fuel, fuelIs γ μ) : Code L).Means fun _ => iprop(∃ μ : Fuel, fuelIs γ μ) :=
  inferInstance
example : (code(∀ ℓ : Layer, layerIs γ ℓ) : Code L).Means fun _ =>
    iprop(∀ ℓ : Layer, layerIs γ ℓ) :=
  inferInstance
example : (code(∀ μ : Fuel, fuelIs γ μ) : Code L).Means fun _ => iprop(∀ μ : Fuel, fuelIs γ μ) :=
  inferInstance

/-- The meaning of a code is its interpretation: it unfolds to the quantifier by `rfl`. -/
example (G : L.Know) : (nested (L := L) γ).pred G =
    iprop(∀ μ : Fuel, ∃ ℓ : Layer, ∃ n : Nat, fuelIs γ μ -∗ layerIs γ ℓ ∗ ⌜n = 0⌝) :=
  rfl

end Meanings

/-! ## The codes of `∃` and `∀` whose body has a code

A handle has the rank above that of the level, which is not in its bound: a quantifier over it
is a code by `HasCode`, in each universe of data. -/

section HasCodes
variable [FragmentIn handles.{3} S] [Handles L] (γ : GName) (p : Code L) (N : NSet Name)

example : HasCode L iprop(∃ n : Nat, ⌜n = 0⌝ ∗ p.handle N) := inferInstance
example : HasCode L iprop(∃ ℓ : Layer, layerIs γ ℓ ∗ p.handle N) := inferInstance
example : HasCode L iprop(∃ μ : Fuel, fuelIs γ μ ∗ p.handle N) := inferInstance
example : HasCode L iprop(∀ n : Nat, ⌜n = 0⌝ -∗ p.handle N) := inferInstance
example : HasCode L iprop(∀ ℓ : Layer, layerIs γ ℓ -∗ p.handle N) := inferInstance
example : HasCode L iprop(∀ μ : Fuel, fuelIs γ μ -∗ p.handle N) := inferInstance
example : HasCode L iprop(∀ μ : Fuel, ∃ ℓ : Layer, ∃ n : Nat,
    fuelIs γ μ -∗ layerIs γ ℓ ∗ ⌜n = 0⌝ ∗ p.handle N) :=
  inferInstance

/-- The code found is the package's binder at the universe of the base. -/
example : (HasCode.code (L := L) iprop(∃ ℓ : Layer, layerIs γ ℓ ∗ p.handle N)) =
    Code.existsData.{2} fun ℓ : Layer => Code.ofHasCode iprop(layerIs γ ℓ ∗ p.handle N) :=
  rfl

/-- Such a proposition is a leaf of `code(…)`, which means it. -/
example : (code(layerIs γ 0 ∗ iprop(∃ μ : Fuel, fuelIs γ μ ∗ p.handle N)) : Code L).Means
    fun _ => iprop(layerIs γ 0 ∗ ∃ μ : Fuel, fuelIs γ μ ∗ p.handle N) :=
  inferInstance

/-- Over the propositions that fit at the rank of the level, the elements of its carrier: the
quantifiers of the connectives over the type code `.carrier`. -/
example : HasCode L iprop(∃ x : Carrier B GF r, lift r x ∗ p.handle N) := inferInstance
example : HasCode L iprop(∀ x : Carrier B GF r, lift r x -∗ p.handle N) := inferInstance

end HasCodes

/-! ## An invariant over such a code, allocated and opened -/

section Invariant
variable (γ γ' : GName) (N : Namespace)

/-- A layer, fuel and a number under binders, with a token. -/
abbrev cell : Code L :=
  code(∃ ℓ : Layer, ∃ μ : Fuel, ∃ n : Nat, layerIs γ ℓ ∗ fuelIs γ' μ ∗ ⌜n = 0⌝ ∗ token γ)

/-- The handle is allocated from the meaning of the code, whose binders are introduced by
`iexists`. -/
theorem cell_alloc (G : L.Know) (ℓ : Layer) (μ : Fuel) :
    layerIs γ ℓ ∗ fuelIs γ' μ ∗ token γ ⊢ L.fupdAt G ⊤ ⊤ ((cell (L := L) γ γ').handle ↑N) := by
  iintro ⟨Hl, Hf, Ht⟩
  iapply Code.handle_alloc
  rw [Code.Means.pred_eq (p := cell γ γ')]
  iexists ℓ, μ, 0
  iframe Hl Hf Ht
  ipureintro
  rfl

/-- `iinv` opens the handle at the meaning of the code and destructs its three binders; the fuel
taken out is replaced by other fuel, and the invariant closed at a new datum of `Type 2`. -/
theorem cell_swap (G : L.Know) (μ' : Fuel) :
    (cell (L := L) γ γ').handle ↑N ∗ fuelIs γ' μ' ⊢
      L.fupdAt G ⊤ ⊤ iprop(∃ μ : Fuel, fuelIs γ' μ) := by
  iintro ⟨#Hinv, Hf'⟩
  iinv Hinv with ⟨%ℓ, %μ, %n, Hl, Hf, %hn, Ht⟩ Hclose
  imod Hclose $$ [Hl Hf' Ht]
  · iexists ℓ, μ', n
    iframe Hl Hf' Ht
    ipureintro
    exact hn
  imodintro
  iexists μ
  iexact Hf

end Invariant

end LantanaTest.ProofMode.CodeBinders

end
