module

public import NoStepIndex.Model.Ghost.Own

/-! # Components of the ghost state

A library does not choose the ghost state of the world. It asks that its own constructor `F` be
a component of the constructor `GF` of the world (`GhostIn F GF`): at every type of stored
propositions, an injection of `F X` into `GF X` that preserves composition, the unit, validity,
the order, updates and the elements that are their own core. A constructor is a component of
itself (`GhostIn.refl`) and of a product that has it on either side (`GhostIn.left`,
`GhostIn.right`), so a world for several libraries is the product of their constructors.

`ownIn r a` owns an element `a` of the component `F` of the ghost state of rank `r`, and
`ownGhostIn f` a family at all ranks at once. Their laws are those of `ownAt` and `ownGhost`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe w u v

/-! ## Products and components -/

/-- The product of two constructors of ghost state. -/
abbrev GProd (G₁ G₂ : Type w → Type w) (X : Type w) : Type w := G₁ X × G₂ X

/-- `F` is a component of `GF`. -/
class GhostIn (F GF : Type w → Type w) [∀ X, UCMRA (F X)] [∀ X, UCMRA (GF X)] where
  /-- The injection of the component. -/
  inj {X : Type w} : F X → GF X
  /-- The injection preserves composition. -/
  inj_op {X : Type w} (a b : F X) : inj (a • b) = inj a • inj b
  /-- The injection preserves the unit. -/
  inj_unit {X : Type w} : inj (unit : F X) = unit
  /-- The injection preserves and reflects validity. -/
  valid_inj_iff {X : Type w} {a : F X} : ✓ inj a ↔ ✓ a
  /-- The injection reflects the order. -/
  ord_of_inj_ord {X : Type w} {a b : F X} : inj a ≼ₒ inj b → a ≼ₒ b
  /-- The injection preserves updates. -/
  inj_updV {X : Type w} {a : F X} {P : F X → Prop} :
    UpdV a P → UpdV (inj a) fun y => ∃ b, y = inj b ∧ P b
  /-- The injection preserves the elements that are their own core. -/
  coreId_inj {X : Type w} (a : F X) [CoreId a] : CoreId (inj a)

namespace GhostIn

variable {F G₁ G₂ : Type w → Type w} [∀ X, UCMRA (F X)] [∀ X, UCMRA (G₁ X)] [∀ X, UCMRA (G₂ X)]

/-- A constructor is a component of itself. -/
instance refl : GhostIn F F where
  inj a := a
  inj_op _ _ := rfl
  inj_unit := rfl
  valid_inj_iff := .rfl
  ord_of_inj_ord h := h
  inj_updV h := fun z hz => let ⟨y, hy, hv⟩ := h z hz; ⟨y, ⟨y, rfl, hy⟩, hv⟩
  coreId_inj _ h := h

/-- A component of the left factor is a component of the product. -/
instance left [GhostIn F G₁] : GhostIn F (GProd G₁ G₂) where
  inj a := (inj a, unit)
  inj_op a b := Prod.ext (inj_op a b) unit_left_id.symm
  inj_unit := Prod.ext inj_unit rfl
  valid_inj_iff := ⟨fun h => valid_inj_iff.1 h.1, fun h => ⟨valid_inj_iff.2 h, unit_valid⟩⟩
  ord_of_inj_ord h := ord_of_inj_ord h.1
  inj_updV h := fun z hz =>
    let ⟨y, ⟨b, e, hb⟩, hv⟩ := inj_updV h z.1 hz.1
    ⟨(y, unit), ⟨b, by rw [e], hb⟩, hv, hz.2⟩
  coreId_inj a _ := haveI := coreId_inj (GF := G₁) a; inferInstance

/-- A component of the right factor is a component of the product. -/
instance right [GhostIn F G₂] : GhostIn F (GProd G₁ G₂) where
  inj a := (unit, inj a)
  inj_op a b := Prod.ext unit_left_id.symm (inj_op a b)
  inj_unit := Prod.ext rfl inj_unit
  valid_inj_iff := ⟨fun h => valid_inj_iff.1 h.2, fun h => ⟨unit_valid, valid_inj_iff.2 h⟩⟩
  ord_of_inj_ord h := ord_of_inj_ord h.2
  inj_updV h := fun z hz =>
    let ⟨y, ⟨b, e, hb⟩, hv⟩ := inj_updV h z.2 hz.2
    ⟨(unit, y), ⟨b, by rw [e], hb⟩, hz.1, hv⟩
  coreId_inj a _ := haveI := coreId_inj (GF := G₂) a; inferInstance

end GhostIn

/-! ## Ownership in a component -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {F : Type (max u v) → Type (max u v)} [∀ X, UCMRA (F X)] [GhostIn F GF]

namespace World

/-- The world whose ghost state is the family `f` of the component `F`. -/
def ghostIn (f : (r : I) → F (Carrier B GF r)) : World I B GF :=
  ghost fun r => GhostIn.inj (f r)

theorem ghostIn_op (f g : (r : I) → F (Carrier B GF r)) :
    (ghostIn f • ghostIn g : World I B GF) = ghostIn (fun r => f r • g r) := by
  unfold ghostIn
  rw [ghost_op]
  exact congrArg ghost (funext fun r => (GhostIn.inj_op (f r) (g r)).symm)

theorem ghostIn_valid_iff {f : (r : I) → F (Carrier B GF r)} :
    ✓ (ghostIn f : World I B GF) ↔ ∀ r, ✓ f r :=
  ghost_valid_iff.trans ⟨fun h r => GhostIn.valid_inj_iff.1 (h r),
    fun h r => GhostIn.valid_inj_iff.2 (h r)⟩

theorem ghostIn_unit :
    (ghostIn (fun r => (unit : F (Carrier B GF r))) : World I B GF) = unit :=
  Prod.ext rfl (funext fun _ => GhostIn.inj_unit)

/-- A family that differs from `g` only at rank `r`, by the element `a`, is `g` with the point
of `a`. -/
theorem ghostIn_eq_op_point {f g : (s : I) → F (Carrier B GF s)} {r : I}
    {a : F (Carrier B GF r)} (hr : f r = g r • a) (hs : ∀ s, s ≠ r → f s = g s) :
    (ghostIn f : World I B GF) = ghostIn g • point r (GhostIn.inj a) := by
  refine Prod.ext unit_left_id.symm (funext fun s => ?_)
  rw [op_snd]
  by_cases h : s = r
  · subst h
    rw [point_snd_self]
    change GhostIn.inj (f s) = _
    rw [hr, GhostIn.inj_op]
    rfl
  · rw [point_snd_of_ne h, unit_right_id]
    change GhostIn.inj (f s) = _
    rw [hs s h]
    rfl

/-- A family and a point of rank `r` that are valid together are valid together at `r`. -/
theorem valid_of_ghostIn_op_point {f : (s : I) → F (Carrier B GF s)} {r : I}
    {a : F (Carrier B GF r)}
    (hv : ✓ (ghostIn f • point r (GhostIn.inj a) : World I B GF)) : ✓ (f r • a) := by
  have h' := hv.2 r
  rw [op_snd, point_snd_self] at h'
  refine GhostIn.valid_inj_iff (GF := GF) |>.1 ?_
  rw [GhostIn.inj_op]
  exact h'

end World

/-- Ownership of the element `a` of the component `F` of the ghost state of rank `r`. -/
def ownIn (r : I) (a : F (Carrier B GF r)) : IProp I B GF := ownAt r (GhostIn.inj a)

/-- Ownership of a family of the component `F`, at all ranks at once. -/
def ownGhostIn (f : (r : I) → F (Carrier B GF r)) : IProp I B GF := ownM (World.ghostIn f)

variable {r s t : I} {a a' : F (Carrier B GF r)}

theorem ownIn_op : (ownIn r (a • a') : IProp I B GF) ⊣⊢ ownIn r a ∗ ownIn r a' := by
  unfold ownIn
  rw [GhostIn.inj_op]
  exact ownAt_op

theorem ownIn_valid : (ownIn r a : IProp I B GF) ⊢ ⌜✓ a⌝ :=
  ownAt_valid.trans (pure_mono GhostIn.valid_inj_iff.1)

/-- An update of a component of the ghost state of one rank. -/
theorem ownIn_updV {P : F (Carrier B GF r) → Prop} (h : UpdV a P) :
    (ownIn r a : IProp I B GF) ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownIn r a' := by
  refine (ownAt_updV (GhostIn.inj_updV h)).trans (BIUpdate.mono ?_)
  refine exists_elim fun y => pure_elim_left fun ⟨b, e, hP⟩ => ?_
  subst e
  exact exists_intro_trans b (and_intro (pure_intro hP) .rfl)

/-- An update to one element. -/
theorem ownIn_updV_eq (h : UpdV a (· = a')) : (ownIn r a : IProp I B GF) ⊢ |==> ownIn r a' := by
  refine (ownIn_updV h).trans (BIUpdate.mono ?_)
  exact exists_elim fun b => pure_elim_left fun e => e ▸ .rfl

theorem ownIn_update (h : a ~~> a') : (ownIn r a : IProp I B GF) ⊢ |==> ownIn r a' :=
  ownIn_updV_eq (UpdV.of_update h)

instance ownIn_persistent [CoreId a] : Persistent (ownIn r a : IProp I B GF) :=
  haveI := GhostIn.coreId_inj (GF := GF) a
  inferInstanceAs (Persistent (ownAt r (GhostIn.inj a)))

/-- The unit is owned for free. -/
theorem ownIn_unit (r : I) : ⊢ (ownIn r (unit : F (Carrier B GF r)) : IProp I B GF) := by
  unfold ownIn
  rw [GhostIn.inj_unit]
  exact ownAt_unit r

/-- A component of the ghost state of rank `s` fits at every rank above `s`. -/
theorem fits_ownIn (hs : s < r) (a : F (Carrier B GF s)) : Fits r (ownIn s a : IProp I B GF) :=
  fits_ownAt hs _

/-- A component of the ghost state of rank `r` does not fit at `r`, unless it is below the
unit. -/
theorem not_fits_ownIn (ha : ✓ a) (hu : ¬a ≼ₒ unit) : ¬Fits r (ownIn r a : IProp I B GF) :=
  not_fits_ownAt (GhostIn.valid_inj_iff.2 ha) fun h =>
    hu (GhostIn.ord_of_inj_ord (GF := GF) (by rw [GhostIn.inj_unit]; exact h))

/-- A component of the ghost state of rank `s` is observed first at its successor. -/
instance HasRank.ownIn (s : I) (a : F (Carrier B GF s)) [e : RankEq (Rank.succ s) t] :
    HasRank (ownIn s a : IProp I B GF) t :=
  HasRank.ownAt s _

/-! ## Families -/

theorem ownGhostIn_op (f g : (s : I) → F (Carrier B GF s)) :
    (ownGhostIn (fun s => f s • g s) : IProp I B GF) ⊣⊢ ownGhostIn f ∗ ownGhostIn g := by
  unfold ownGhostIn
  rw [← World.ghostIn_op]
  exact ownM_op _ _

theorem ownGhostIn_valid {f : (s : I) → F (Carrier B GF s)} :
    (ownGhostIn f : IProp I B GF) ⊢ ⌜∀ s, ✓ f s⌝ :=
  (ownM_valid _).trans (pure_mono World.ghostIn_valid_iff.1)

/-- The family of units is owned for free. -/
theorem ownGhostIn_unit :
    ⊢ (ownGhostIn (fun s => (unit : F (Carrier B GF s))) : IProp I B GF) := by
  unfold ownGhostIn
  rw [World.ghostIn_unit]
  exact ownM_unit_emp.2

/-- One rank splits off a family. -/
theorem ownGhostIn_split {f g : (s : I) → F (Carrier B GF s)}
    (hr : f r = g r • a) (hs : ∀ s, s ≠ r → f s = g s) :
    (ownGhostIn f : IProp I B GF) ⊣⊢ ownGhostIn g ∗ ownIn r a := by
  unfold ownGhostIn ownIn ownAt
  rw [World.ghostIn_eq_op_point hr hs]
  exact ownM_op _ _

/-- A family and an element of rank `r` are valid together at `r`. -/
theorem ownGhostIn_ownIn_valid {f : (s : I) → F (Carrier B GF s)} :
    (ownGhostIn f ∗ ownIn r a : IProp I B GF) ⊢ ⌜✓ (f r • a)⌝ :=
  (ownM_op _ _).2.trans ((ownM_valid _).trans (pure_mono World.valid_of_ghostIn_op_point))

/-- A family that is the unit from `r` on fits at `r`. -/
theorem fits_ownGhostIn {f : (s : I) → F (Carrier B GF s)} (hf : ∀ s, ¬s < r → f s = unit) :
    Fits r (ownGhostIn f : IProp I B GF) :=
  fits_ownM (livesBelow_ghost fun s hs => by rw [hf s hs]; exact GhostIn.inj_unit)

end

end NoStepIndex

end

end
