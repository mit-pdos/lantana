module

public import NoStepIndex.Model.Tower.HasRank

/-! # Components of the ghost state

The ghost state of rank `r` is a component of the world (`Component.point r`). A library asks
that its constructor `F` be a component of the constructor `GF` of the world (`GhostIn F GF`),
which instance search finds in a product of constructors (`GProd`). `ownIn r a` owns an element
of `F` at rank `r`, with the laws of `ownOf`, and `ownGhostIn f` a family at all ranks at once;
ownership at rank `r` does not fit at `r` (`not_fits_ownIn`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe w u v

/-! ## The ghost state of a rank -/

section Point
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
  inj_updateV h := fun z hz => by
    obtain ⟨a', hP, ha'⟩ :=
      h (z.2 r) (by simpa only [World.op_snd, World.point_snd_self] using hz.2 r)
    refine ⟨World.point r a', ⟨a', rfl, hP⟩, hz.1, fun s => ?_⟩
    by_cases hs : s = r
    · subst hs
      simpa only [World.op_snd, World.point_snd_self] using ha'
    · simpa only [World.op_snd, World.point_snd_of_ne hs] using hz.2 s
  coreId_inj a _ := ⟨by rw [World.pcore_eq, World.point_core, core_eqv_self]⟩

end Point

/-! ## Products and components -/

/-- The product of two constructors of ghost state. -/
abbrev GProd (F₁ F₂ : Type w → Type w) (X : Type w) : Type w := F₁ X × F₂ X

/-- `F` is a component of `GF`. -/
abbrev GhostIn (F GF : Type w → Type w) [∀ X, UCMRA (F X)] [∀ X, UCMRA (GF X)] : Type (w + 1) :=
  ∀ X, Component (F X) (GF X)

/-! ## Ownership in a component -/

section Ownership
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {F : Type (max u v) → Type (max u v)} [∀ X, UCMRA (F X)] [GhostIn F GF]

/-- Ownership of the element `a` of the component `F` of the ghost state of rank `r`. -/
abbrev ownIn (r : I) (a : F (Carrier B GF r)) : IProp I B GF :=
  ownOf ((Component.point r).comp inferInstance) a

variable {r s t : I} {a : F (Carrier B GF r)}

theorem fits_ownIn (hs : s < r) (a : F (Carrier B GF s)) : Fits r (ownIn s a : IProp I B GF) :=
  fits_ownM (livesBelow_point hs _)

/-- Owning a valid element of rank `r` that is not below the unit does not fit at `r`. -/
theorem not_fits_ownIn (ha : ✓ a) (hu : ¬a ≼ₒ unit) : ¬Fits r (ownIn r a : IProp I B GF) :=
  not_fits_of_point (ownOf_holds_inj ha) fun h => hu (ord_unit_of_ownOf_holds h)

/-- Ownership at rank `r` that holds at a section below `r` owns an element below the unit. -/
theorem ord_unit_of_ownIn_holds_sect {u : WorldBelow B GF r}
    (hw : (ownIn r a : IProp I B GF).holds (sect r u)) : a ≼ₒ unit := by
  have h' := (World.ord_iff.mp (ownM_holds.mp hw).2).2 r
  change (World.point _ _).2 _ ≼ₒ _ at h'
  rw [World.point_snd_self, sect_eq_glue, glue_snd_of_not_lt _ _ Std.lt_irrefl] at h'
  exact Component.ord_of_inj_ord (B := GF (Carrier B GF r))
    (by rw [Component.inj_unit]; exact h')

instance HasRank.ownIn (s : I) (a : F (Carrier B GF s)) [e : RankEq (Rank.succ s) t] :
    HasRank (ownIn s a : IProp I B GF) t :=
  HasRank.ownM_point s _

/-! ## Families -/

namespace World

/-- The world with the unit base whose ghost state is the family `f` of the component `F`. -/
def ghostIn (f : (r : I) → F (Carrier B GF r)) : World I B GF :=
  (unit, fun r => Component.inj (f r))

theorem ghostIn_op (f g : (r : I) → F (Carrier B GF r)) :
    (ghostIn f • ghostIn g : World I B GF) = ghostIn (fun r => f r • g r) :=
  Prod.ext unit_left_id (funext fun r => (Component.inj_op (f r) (g r)).symm)

theorem ghostIn_valid_iff {f : (r : I) → F (Carrier B GF r)} :
    ✓ (ghostIn f : World I B GF) ↔ ∀ r, ✓ f r :=
  ⟨fun h r => Component.valid_inj_iff.1 (h.2 r),
    fun h => ⟨unit_valid, fun r => Component.valid_inj_iff.2 (h r)⟩⟩

theorem base_op_ghostIn_valid_iff {b : B} {f : (r : I) → F (Carrier B GF r)} :
    ✓ (base b • ghostIn f : World I B GF) ↔ ✓ b ∧ ∀ r, ✓ f r := by
  have e : (base b • ghostIn f : World I B GF) = (b, fun r => Component.inj (f r)) :=
    Prod.ext unit_right_id (funext fun _ => unit_left_id)
  rw [e]
  exact and_congr_right fun _ => forall_congr' fun _ => Component.valid_inj_iff

theorem ghostIn_eq_op_point {f g : (s : I) → F (Carrier B GF s)} (hr : f r = g r • a)
    (hs : ∀ s, s ≠ r → f s = g s) :
    (ghostIn f : World I B GF) = ghostIn g • point r (Component.inj a) := by
  refine Prod.ext unit_left_id.symm (funext fun s => ?_)
  rw [op_snd]
  by_cases h : s = r
  · subst h
    rw [point_snd_self]
    change Component.inj (f s) = _
    rw [hr, Component.inj_op]
    rfl
  · rw [point_snd_of_ne h, unit_right_id]
    change Component.inj (f s) = _
    rw [hs s h]
    rfl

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

theorem ownGhostIn_split {f g : (s : I) → F (Carrier B GF s)}
    (hr : f r = g r • a) (hs : ∀ s, s ≠ r → f s = g s) :
    (ownGhostIn f : IProp I B GF) ⊣⊢ ownGhostIn g ∗ ownIn r a := by
  unfold ownGhostIn
  rw [World.ghostIn_eq_op_point hr hs]
  exact ownM_op _ _

theorem ownGhostIn_ownIn_valid {f : (s : I) → F (Carrier B GF s)} :
    (ownGhostIn f ∗ ownIn r a : IProp I B GF) ⊢ ⌜✓ (f r • a)⌝ :=
  (ownM_op _ _).2.trans ((ownM_valid _).trans (pure_mono World.valid_of_ghostIn_op_point))

theorem fits_ownGhostIn {f : (s : I) → F (Carrier B GF s)} (hf : ∀ s, ¬s < r → f s = unit) :
    Fits r (ownGhostIn f : IProp I B GF) :=
  fits_ownM (livesBelow_iff.mpr fun s hs =>
    (congrArg Component.inj (hf s hs)).trans Component.inj_unit)

end Ownership

end NoStepIndex

end
