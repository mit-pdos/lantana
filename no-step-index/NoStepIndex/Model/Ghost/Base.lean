module

public import NoStepIndex.Model.Ghost.Names

/-! # First-order ghost state: components of the base

The base `B` of the world is first-order state: it holds no proposition, and owning it fits at
every rank, the least included. A library does not choose the base. It asks that its algebra
`A` be a component of it (`BaseIn A B`): an injection of `A` into `B` that preserves
composition, the unit, validity, the order, updates and the elements that are their own core.
An algebra is a component of itself (`BaseIn.refl`) and of a product that has it on either side
(`BaseIn.left`, `BaseIn.right`), so the base of a development is the product of the algebras of
its libraries.

`ownBaseIn a` owns an element of a component. `ownBaseNamed γ a` owns an element under a ghost
name, in the component of finite maps from names to `A`, and a fresh name is allocated for any
valid element (`ownBaseNamed_alloc`).

This is the first-order half of `NoStepIndex/Model/Ghost/In.lean` and
`NoStepIndex/Model/Ghost/Named.lean`, with the same rules and no rank. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe w u v

/-! ## Components -/

/-- `A` is a component of the base `B`. -/
class BaseIn (A : Type w) (B : Type v) [UCMRA A] [UCMRA B] where
  /-- The injection of the component. -/
  inj : A → B
  /-- The injection preserves composition. -/
  inj_op (a b : A) : inj (a • b) = inj a • inj b
  /-- The injection preserves the unit. -/
  inj_unit : inj (unit : A) = unit
  /-- The injection preserves and reflects validity. -/
  valid_inj_iff {a : A} : ✓ inj a ↔ ✓ a
  /-- The injection reflects the order. -/
  ord_of_inj_ord {a b : A} : inj a ≼ₒ inj b → a ≼ₒ b
  /-- The injection preserves updates. -/
  inj_updV {a : A} {P : A → Prop} : UpdV a P → UpdV (inj a) fun y => ∃ b, y = inj b ∧ P b
  /-- The injection preserves the elements that are their own core. -/
  coreId_inj (a : A) [CoreId a] : CoreId (inj a)

namespace BaseIn

variable {A : Type w} {B₁ B₂ : Type v} [UCMRA A] [UCMRA B₁] [UCMRA B₂]

/-- An algebra is a component of itself. -/
instance refl : BaseIn A A where
  inj a := a
  inj_op _ _ := rfl
  inj_unit := rfl
  valid_inj_iff := .rfl
  ord_of_inj_ord h := h
  inj_updV h := fun z hz => let ⟨y, hy, hv⟩ := h z hz; ⟨y, ⟨y, rfl, hy⟩, hv⟩
  coreId_inj _ h := h

/-- A component of the left factor is a component of the product. -/
instance left [BaseIn A B₁] : BaseIn A (B₁ × B₂) where
  inj a := (inj a, unit)
  inj_op a b := Prod.ext (inj_op a b) unit_left_id.symm
  inj_unit := Prod.ext inj_unit rfl
  valid_inj_iff := ⟨fun h => valid_inj_iff.1 h.1, fun h => ⟨valid_inj_iff.2 h, unit_valid⟩⟩
  ord_of_inj_ord h := ord_of_inj_ord h.1
  inj_updV h := fun z hz =>
    let ⟨y, ⟨b, e, hb⟩, hv⟩ := inj_updV h z.1 hz.1
    ⟨(y, unit), ⟨b, by rw [e], hb⟩, hv, hz.2⟩
  coreId_inj a _ := haveI := coreId_inj (B := B₁) a; inferInstance

/-- A component of the right factor is a component of the product. -/
instance right [BaseIn A B₂] : BaseIn A (B₁ × B₂) where
  inj a := (unit, inj a)
  inj_op a b := Prod.ext unit_left_id.symm (inj_op a b)
  inj_unit := Prod.ext rfl inj_unit
  valid_inj_iff := ⟨fun h => valid_inj_iff.1 h.2, fun h => ⟨unit_valid, valid_inj_iff.2 h⟩⟩
  ord_of_inj_ord h := ord_of_inj_ord h.2
  inj_updV h := fun z hz =>
    let ⟨y, ⟨b, e, hb⟩, hv⟩ := inj_updV h z.2 hz.2
    ⟨(unit, y), ⟨b, by rw [e], hb⟩, hz.1, hv⟩
  coreId_inj a _ := haveI := coreId_inj (B := B₂) a; inferInstance

end BaseIn

/-! ## Ownership in a component of the base -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {A : Type w} [UCMRA A] [BaseIn A B]

/-- Ownership of the element `a` of the component `A` of the base. -/
def ownBaseIn (a : A) : IProp I B GF := ownBase (BaseIn.inj a)

variable {a a' : A}

theorem ownBaseIn_op : (ownBaseIn (a • a') : IProp I B GF) ⊣⊢ ownBaseIn a ∗ ownBaseIn a' := by
  unfold ownBaseIn
  rw [BaseIn.inj_op]
  exact ownBase_op

theorem ownBaseIn_valid : (ownBaseIn a : IProp I B GF) ⊢ ⌜✓ a⌝ :=
  ownBase_valid.trans (pure_mono BaseIn.valid_inj_iff.1)

/-- An update of a component of the base. -/
theorem ownBaseIn_updV {P : A → Prop} (h : UpdV a P) :
    (ownBaseIn a : IProp I B GF) ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownBaseIn a' := by
  refine (ownBase_updV (BaseIn.inj_updV h)).trans (BIUpdate.mono ?_)
  refine exists_elim fun y => pure_elim_left fun ⟨b, e, hP⟩ => ?_
  subst e
  exact exists_intro_trans b (and_intro (pure_intro hP) .rfl)

/-- An update to one element. -/
theorem ownBaseIn_updV_eq (h : UpdV a (· = a')) :
    (ownBaseIn a : IProp I B GF) ⊢ |==> ownBaseIn a' := by
  refine (ownBaseIn_updV h).trans (BIUpdate.mono ?_)
  exact exists_elim fun b => pure_elim_left fun e => e ▸ .rfl

theorem ownBaseIn_update (h : a ~~> a') : (ownBaseIn a : IProp I B GF) ⊢ |==> ownBaseIn a' :=
  ownBaseIn_updV_eq (UpdV.of_update h)

/-- A non-deterministic update of a discrete component. -/
theorem ownBaseIn_updateP [ORA.Discrete A] {P : A → Prop} (h : a ~~>: P) :
    (ownBaseIn a : IProp I B GF) ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownBaseIn a' :=
  ownBaseIn_updV (UpdV.of_updateP h)

instance ownBaseIn_persistent [CoreId a] : Persistent (ownBaseIn a : IProp I B GF) :=
  haveI := BaseIn.coreId_inj (B := B) a
  inferInstanceAs (Persistent (ownBase (BaseIn.inj a)))

/-- Ownership of the unit is `emp`. -/
theorem ownBaseIn_unit_emp : (ownBaseIn (unit : A) : IProp I B GF) ⊣⊢ emp := by
  unfold ownBaseIn ownBase
  rw [BaseIn.inj_unit, World.base_unit]
  exact ownM_unit_emp

/-- The unit is owned for free. -/
theorem ownBaseIn_unit : ⊢ (ownBaseIn (unit : A) : IProp I B GF) :=
  ownBaseIn_unit_emp.2

/-- A component of the base fits at every rank. -/
theorem fits_ownBaseIn (r : I) (a : A) : Fits r (ownBaseIn a : IProp I B GF) :=
  fits_ownBase r _

/-- A component of the base is observed at the least rank. -/
instance HasRank.ownBaseIn (a : A) : HasRank (ownBaseIn a : IProp I B GF) Rank.zero :=
  HasRank.ownBase _

end

/-! ## A base that is a product -/

section
variable {I : Type u} [Rank I] {B₁ B₂ : Type v} [UCMRA B₁] [UCMRA B₂]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]

/-- Ownership of an element of a product is ownership of its two components. -/
theorem ownBase_pair (a : B₁) (b : B₂) :
    (ownBase (a, b) : IProp I (B₁ × B₂) GF) ⊣⊢
      ownBaseIn (B := B₁ × B₂) a ∗ ownBaseIn (B := B₁ × B₂) b := by
  have e : ((a, b) : B₁ × B₂) = (a, unit) • (unit, b) :=
    Prod.ext unit_right_id.symm unit_left_id.symm
  rw [e]
  exact ownBase_op

end

/-! ## Names -/

/-- First-order ghost state with names: finite maps from names to elements of `A`. -/
abbrev BNamed (A : Type w) : Type w := GenMap A

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {A : Type w} [CMRA A] [BaseIn (BNamed A) B]

/-- Ownership of the element `a` of `A` under the ghost name `γ`, in the base. -/
def ownBaseNamed (γ : GName) (a : A) : IProp I B GF :=
  ownBaseIn (A := BNamed A) (GenMap.singleton γ a)

variable {γ : GName} {a a' : A}

theorem ownBaseNamed_op :
    (ownBaseNamed γ (a • a') : IProp I B GF) ⊣⊢ ownBaseNamed γ a ∗ ownBaseNamed γ a' := by
  unfold ownBaseNamed
  rw [← GenMap.singleton_map_op]
  exact ownBaseIn_op

theorem ownBaseNamed_valid : (ownBaseNamed γ a : IProp I B GF) ⊢ ⌜✓ a⌝ :=
  ownBaseIn_valid.trans (pure_mono fun h => by
    have := h γ
    rwa [GenMap.singleton_map_in] at this)

/-- A fresh name for any valid element. -/
theorem ownBaseNamed_alloc (ha : ✓ a) : ⊢ (|==> ∃ γ, ownBaseNamed γ a : IProp I B GF) := by
  refine (ownBaseIn_unit (A := BNamed A)).trans ?_
  refine (ownBaseIn_updV (GenMap.alloc_updV ha)).trans (BIUpdate.mono ?_)
  refine exists_elim fun m => pure_elim_left fun ⟨γ, e⟩ => ?_
  subst e
  exact exists_intro_trans γ .rfl

/-- An update of the element of one name. -/
theorem ownBaseNamed_update (h : a ~~> a') :
    (ownBaseNamed γ a : IProp I B GF) ⊢ |==> ownBaseNamed γ a' :=
  ownBaseIn_updV_eq (A := BNamed A) (GenMap.singleton_updV h)

instance ownBaseNamed_persistent [CoreId a] : Persistent (ownBaseNamed γ a : IProp I B GF) :=
  inferInstanceAs (Persistent (ownBaseIn (A := BNamed A) (GenMap.singleton γ a)))

/-- Named first-order ghost state fits at every rank. -/
theorem fits_ownBaseNamed (r : I) (γ : GName) (a : A) :
    Fits r (ownBaseNamed γ a : IProp I B GF) :=
  fits_ownBaseIn (A := BNamed A) r _

/-- Named first-order ghost state is observed at the least rank. -/
instance HasRank.ownBaseNamed (γ : GName) (a : A) :
    HasRank (ownBaseNamed γ a : IProp I B GF) Rank.zero :=
  HasRank.ownBaseIn (A := BNamed A) _

end

end NoStepIndex

end

end
