import NoStepIndex.Model.Tower.HasRank

/-! # Components of the ghost state

The ghost state of rank `r` is a component of the world (`Component.point r`; `Component`,
`Model/Logic/Own.lean`). A library does not choose the ghost state of the world. It asks that its
own constructor `F` be a component of the constructor `GF` of the world (`GhostIn F GF`): at every
type of stored propositions, `F X` is a component of `GF X`. Instance search finds a constructor
in itself and in a product that has it on either side (`GProd`), so a world for several libraries
is the product of their constructors.

`ownIn r a` owns an element `a` of the component `F` of the ghost state of rank `r`, with the
laws of `ownOf`, and `ownGhostIn f` a family at all ranks at once. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe w u v

/-! ## Products and components -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The ghost state of rank `r` is a component of the world. -/
@[instance_reducible] def Component.point (r : I) :
    Component (GF (Carrier B GF r)) (World I B GF) where
  inj := World.point r
  inj_op a a' := (World.point_op r a a').symm
  inj_unit := World.point_unit r
  valid_inj_iff := World.point_valid_iff
  ord_of_inj_ord h := by
    have h' := h.2 r
    rwa [World.point_snd_self, World.point_snd_self] at h'
  inj_updV h := fun z hz => by
    obtain ⟨a', hP, ha'⟩ :=
      h (z.2 r) (by simpa only [World.op_snd, World.point_snd_self] using hz.2 r)
    refine ⟨World.point r a', ⟨a', rfl, hP⟩, hz.1, fun s => ?_⟩
    by_cases hs : s = r
    · subst hs
      simpa only [World.op_snd, World.point_snd_self] using ha'
    · simpa only [World.op_snd, World.point_snd_of_ne hs] using hz.2 s
  coreId_inj a _ := ⟨by rw [World.pcore_eq, World.point_core, core_eqv_self]⟩

end

/-- The product of two constructors of ghost state. -/
abbrev GProd (G₁ G₂ : Type w → Type w) (X : Type w) : Type w := G₁ X × G₂ X

/-- `F` is a component of `GF`. -/
abbrev GhostIn (F GF : Type w → Type w) [∀ X, UCMRA (F X)] [∀ X, UCMRA (GF X)] : Type (w + 1) :=
  ∀ X, Component (F X) (GF X)

/-! ## Ownership in a component -/

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {F : Type (max u v) → Type (max u v)} [∀ X, UCMRA (F X)] [GhostIn F GF]

/-- Ownership of the element `a` of the component `F` of the ghost state of rank `r`. -/
abbrev ownIn (r : I) (a : F (Carrier B GF r)) : IProp I B GF :=
  ownOf ((Component.point r).comp inferInstance) a

variable {r s t : I} {a : F (Carrier B GF r)}

/-- A component of the ghost state of rank `s` fits at every rank above `s`. -/
theorem fits_ownIn (hs : s < r) (a : F (Carrier B GF s)) : Fits r (ownIn s a : IProp I B GF) :=
  fits_ownM (livesBelow_point hs _)

/-- A component of the ghost state of rank `r` does not fit at `r`, unless it is below the
unit. -/
theorem not_fits_ownIn (ha : ✓ a) (hu : ¬a ≼ₒ unit) : ¬Fits r (ownIn r a : IProp I B GF) :=
  not_fits_of_point (ownOf_holds_inj ha) fun h => hu (ord_unit_of_ownOf_holds h)

/-- A component of the ghost state of rank `s` is observed first at its successor. -/
instance HasRank.ownIn (s : I) (a : F (Carrier B GF s)) [e : RankEq (Rank.succ s) t] :
    HasRank (ownIn s a : IProp I B GF) t :=
  HasRank.ownM_point s _

/-! ## Families -/

namespace World

/-- The world whose ghost state is the family `f` of the component `F`. -/
def ghostIn (f : (r : I) → F (Carrier B GF r)) : World I B GF :=
  ghost fun r => Component.inj (f r)

theorem ghostIn_op (f g : (r : I) → F (Carrier B GF r)) :
    (ghostIn f • ghostIn g : World I B GF) = ghostIn (fun r => f r • g r) := by
  unfold ghostIn
  rw [ghost_op]
  exact congrArg ghost (funext fun r => (Component.inj_op (f r) (g r)).symm)

theorem ghostIn_valid_iff {f : (r : I) → F (Carrier B GF r)} :
    ✓ (ghostIn f : World I B GF) ↔ ∀ r, ✓ f r :=
  ghost_valid_iff.trans ⟨fun h r => Component.valid_inj_iff.1 (h r),
    fun h r => Component.valid_inj_iff.2 (h r)⟩

theorem ghostIn_unit :
    (ghostIn (fun r => (unit : F (Carrier B GF r))) : World I B GF) = unit :=
  Prod.ext rfl (funext fun _ => Component.inj_unit)

/-- A family that differs from `g` only at rank `r`, by the element `a`, is `g` with the point
of `a`. -/
theorem ghostIn_eq_op_point {f g : (s : I) → F (Carrier B GF s)} (hr : f r = g r • a)
    (hs : ∀ s, s ≠ r → f s = g s) :
    (ghostIn f : World I B GF) = ghostIn g • point r (Component.inj a) := by
  refine Prod.ext unit_left_id.symm (funext fun s => ?_)
  rw [op_snd]
  by_cases h : s = r
  · subst h
    rw [point_snd_self]
    show Component.inj (f s) = _
    rw [hr, Component.inj_op]
    rfl
  · rw [point_snd_of_ne h, unit_right_id]
    show Component.inj (f s) = _
    rw [hs s h]
    rfl

/-- A family and a point of rank `r` that are valid together are valid together at `r`. -/
theorem valid_of_ghostIn_op_point {f : (s : I) → F (Carrier B GF s)}
    (hv : ✓ (ghostIn f • point r (Component.inj a) : World I B GF)) : ✓ (f r • a) := by
  have h' := hv.2 r
  rw [op_snd, point_snd_self] at h'
  refine Component.valid_inj_iff (B := GF (Carrier B GF r)) |>.1 ?_
  rw [Component.inj_op]
  exact h'

end World

/-- Ownership of a family of the component `F`, at all ranks at once. -/
def ownGhostIn (f : (r : I) → F (Carrier B GF r)) : IProp I B GF := ownM (World.ghostIn f)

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
  unfold ownGhostIn
  rw [World.ghostIn_eq_op_point hr hs]
  exact ownM_op _ _

/-- A family and an element of rank `r` are valid together at `r`. -/
theorem ownGhostIn_ownIn_valid {f : (s : I) → F (Carrier B GF s)} :
    (ownGhostIn f ∗ ownIn r a : IProp I B GF) ⊢ ⌜✓ (f r • a)⌝ :=
  (ownM_op _ _).2.trans ((ownM_valid _).trans (pure_mono World.valid_of_ghostIn_op_point))

/-- A family that is the unit from `r` on fits at `r`. -/
theorem fits_ownGhostIn {f : (s : I) → F (Carrier B GF s)} (hf : ∀ s, ¬s < r → f s = unit) :
    Fits r (ownGhostIn f : IProp I B GF) :=
  fits_ownM (livesBelow_ghost fun s hs => by rw [hf s hs]; exact Component.inj_unit)

end

end NoStepIndex

end
