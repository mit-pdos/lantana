module

public import NoStepIndex.Model.Tower.HasRank

/-! # Ownership of ghost state

The world of the tower is `B × ((r : I) → GF (Carrier B GF r))`: a base, and at every rank the
ghost state `GF` at the carrier of that rank. This file gives the two forms of ownership and
their laws, for any `GF`.

* `ownBase b` owns the base `b`. It fits at every rank.
* `ownAt r a` owns the element `a` of the ghost state of rank `r`. It fits at every rank above
  `r` (`fits_ownAt`) and not at `r` itself (`not_fits_ownAt`): higher-order ghost state is
  predicative.
* `ownGhost f` owns a family `f` of ghost state at all ranks at once, for resources that are
  spread over infinitely many ranks.

Updates are stated for the validity without an index: `UpdV x P` says that every frame that is
valid with `x` is valid with some `y` in `P`. A frame-preserving update of Iris-Lean is one
(`UpdV.of_update`), and `UpdV` needs no discreteness (`bupd_ownM_updV`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred
open ORA (core pcore unit)

universe u v

/-! ## Updates for the validity without an index -/

section UpdV
variable {M : Type _} [UORA M]

/-- Every frame that is valid with `x` is valid with some `y` in `P`. -/
def UpdV (x : M) (P : M → Prop) : Prop := ∀ z, ✓ (x • z) → ∃ y, P y ∧ ✓ (y • z)

/-- A frame-preserving update is one. -/
theorem UpdV.of_update {x y : M} (h : x ~~> y) : UpdV x (· = y) :=
  fun z hz => ⟨y, rfl, valid_iff_validN.mpr fun n => Update.total.mp h n z hz.validN⟩

/-- A non-deterministic frame-preserving update of a discrete algebra is one. -/
theorem UpdV.of_updateP [ORA.Discrete M] {x : M} {P : M → Prop} (h : x ~~>: P) : UpdV x P :=
  UpdateP.discrete_total.mp h

theorem UpdV.weaken {x : M} {P Q : M → Prop} (h : UpdV x P) (hPQ : ∀ y, P y → Q y) : UpdV x Q :=
  fun z hz => let ⟨y, hy, hv⟩ := h z hz; ⟨y, hPQ y hy, hv⟩

/-- An update is a basic update of ownership. -/
theorem bupd_ownM_updV {x : M} {P : M → Prop} (h : UpdV x P) :
    ownM x ⊢ |==> ∃ y, ⌜P y⌝ ∧ ownM y :=
  bupd_ownM_updateP_of_valid h

end UpdV

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-! ## Updates of the world -/

namespace World

variable {r : I} {a a' : GF (Carrier B GF r)}

/-- An update of the ghost state of one rank is an update of its point. -/
theorem point_updV {P : GF (Carrier B GF r) → Prop} (h : UpdV a P) :
    UpdV (point r a : World I B GF) fun w => ∃ a', w = point r a' ∧ P a' := by
  intro z hz
  have hzr : ✓ (a • z.2 r) := by
    have h' : ✓ ((point r a).2 r • z.2 r) := hz.2 r
    rwa [point_snd_self] at h'
  obtain ⟨a', hP, ha'⟩ := h (z.2 r) hzr
  refine ⟨point r a', ⟨a', rfl, hP⟩, hz.1, fun s => ?_⟩
  by_cases hs : s = r
  · subst hs
    change ✓ ((point s a').2 s • z.2 s)
    rw [point_snd_self]
    exact ha'
  · change ✓ ((point r a').2 s • z.2 s)
    rw [point_snd_of_ne hs]
    have h' : ✓ ((point r a).2 s • z.2 s) := hz.2 s
    rwa [point_snd_of_ne hs] at h'

/-- An update of the base is an update of its base world. -/
theorem base_updV {b : B} {P : B → Prop} (h : UpdV b P) :
    UpdV (base b : World I B GF) fun w => ∃ b', w = base b' ∧ P b' := by
  intro z hz
  obtain ⟨b', hP, hb'⟩ := h z.1 hz.1
  refine ⟨base b', ⟨b', rfl, hP⟩, hb', fun s => ?_⟩
  have hs := hz.2 s
  rw [op_snd] at hs ⊢
  exact hs

/-- A frame-preserving update of the ghost state of one rank is one of its point. -/
theorem point_update (h : a ~~> a') : point r a ~~> (point r a' : World I B GF) := by
  refine Update.total.mpr fun n z hz => ⟨hz.1, fun s => ?_⟩
  have hzs := hz.2 s
  by_cases hs : s = r
  · subst hs
    have hzs' : ✓{n} (a • z.2 s) := by rw [← point_snd_self s a]; exact hzs
    change ✓{n} ((point s a').2 s • z.2 s)
    rw [point_snd_self]
    exact Update.total.mp h n _ hzs'
  · change ✓{n} ((point r a').2 s • z.2 s)
    rw [point_snd_of_ne hs]
    have : ✓{n} ((point r a).2 s • z.2 s) := hzs
    rwa [point_snd_of_ne hs] at this

/-- An update of the base is an update of its base world. -/
theorem base_update {b b' : B} (h : b ~~> b') :
    (World.base b : World I B GF) ~~> World.base b' :=
  Update.prod (World.base b) h Update.id

/-- A non-deterministic update of the base is one of its base world. -/
theorem base_updateP {b : B} {P : B → Prop} (h : b ~~>: P) :
    (base b : World I B GF) ~~>: fun w => ∃ b', w = base b' ∧ P b' :=
  UpdateP.prod (Q := (· = unit)) h (UpdateP.id rfl) fun b' _ hb' e => ⟨b', by rw [e]; rfl, hb'⟩

theorem base_ord_mono {b₁ b₂ : B} (h : b₁ ≼ₒ b₂) : (base b₁ : World I B GF) ≼ₒ base b₂ :=
  ⟨h, ord_refl _⟩

/-- The base world of a persistent base resource is persistent. -/
instance base_coreId (b : B) [CoreId b] : CoreId (base b : World I B GF) :=
  ⟨by rw [pcore_eq, base_core, core_eqv_self]⟩

/-- The point of a persistent element is persistent. -/
instance point_coreId (a : GF (Carrier B GF r)) [CoreId a] :
    CoreId (point r a : World I B GF) :=
  ⟨by rw [pcore_eq, point_core, core_eqv_self]⟩

end World

/-! ## Ownership -/

/-- Ownership of the base `b`. -/
def ownBase (b : B) : IProp I B GF := ownM (World.base b)

/-- Ownership of the element `a` of the ghost state of rank `r`. -/
def ownAt (r : I) (a : GF (Carrier B GF r)) : IProp I B GF := ownM (World.point r a)

/-- Ownership of a family of ghost state, at all ranks at once. -/
def ownGhost (f : (r : I) → GF (Carrier B GF r)) : IProp I B GF := ownM (World.ghost f)

variable {r s t : I} {a a' : GF (Carrier B GF r)} {b b' : B}

theorem ownBase_op : (ownBase (b • b') : IProp I B GF) ⊣⊢ ownBase b ∗ ownBase b' := by
  unfold ownBase
  rw [← World.base_op]
  exact ownM_op _ _

theorem ownBase_valid : (ownBase b : IProp I B GF) ⊢ ⌜✓ b⌝ :=
  (ownM_valid _).trans (pure_mono World.base_valid_iff.1)

/-- An update of the base. -/
theorem ownBase_updV {P : B → Prop} (h : UpdV b P) :
    (ownBase b : IProp I B GF) ⊢ |==> ∃ b', ⌜P b'⌝ ∧ ownBase b' := by
  refine (bupd_ownM_updV (World.base_updV h)).trans (BIUpdate.mono ?_)
  refine exists_elim fun w => pure_elim_left fun ⟨b', e, hP⟩ => ?_
  subst e
  exact exists_intro_trans b' (and_intro (pure_intro hP) .rfl)

instance ownBase_persistent [CoreId b] : Persistent (ownBase b : IProp I B GF) :=
  inferInstanceAs (Persistent (ownM (World.base b)))

/-- The unit is owned for free. -/
theorem ownBase_unit : ⊢ (ownBase (unit : B) : IProp I B GF) := by
  unfold ownBase
  rw [World.base_unit]
  exact ownM_unit_emp.2

theorem ownAt_op : ownAt r (a • a') ⊣⊢ ownAt r a ∗ ownAt r a' := by
  unfold ownAt
  rw [← World.point_op]
  exact ownM_op _ _

theorem ownAt_valid : ownAt r a ⊢ ⌜✓ a⌝ :=
  (ownM_valid _).trans (pure_mono World.point_valid_iff.1)

/-- An update of the ghost state of one rank. -/
theorem ownAt_updV {P : GF (Carrier B GF r) → Prop} (h : UpdV a P) :
    ownAt r a ⊢ |==> ∃ a', ⌜P a'⌝ ∧ ownAt r a' := by
  refine (bupd_ownM_updV (World.point_updV h)).trans (BIUpdate.mono ?_)
  refine exists_elim fun w => pure_elim_left fun ⟨a', e, hP⟩ => ?_
  subst e
  exact exists_intro_trans a' (and_intro (pure_intro hP) .rfl)

theorem ownAt_update (h : a ~~> a') : ownAt r a ⊢ |==> ownAt r a' :=
  bupd_ownM_update (World.point_update h)

instance ownAt_persistent [CoreId a] : Persistent (ownAt r a) :=
  inferInstanceAs (Persistent (ownM (World.point r a)))

/-- The unit is owned for free. -/
theorem ownAt_unit (r : I) : ⊢ (ownAt r unit : IProp I B GF) := by
  unfold ownAt
  rw [World.point_unit]
  exact ownM_unit_emp.2

/-- Ghost state of rank `s` fits at every rank above `s`. -/
theorem fits_ownAt (hs : s < r) (a : GF (Carrier B GF s)) : Fits r (ownAt s a) :=
  fits_ownM (livesBelow_point hs a)

/-- Ghost state of rank `r` does not fit at `r`, unless it is below the unit. -/
theorem not_fits_ownAt (ha : ✓ a) (hu : ¬a ≼ₒ unit) : ¬Fits r (ownAt r a) :=
  not_fits_ownM_point ha hu

/-- The base fits at every rank. -/
theorem fits_ownBase (r : I) (b : B) : Fits r (ownBase b : IProp I B GF) :=
  fits_ownM (livesBelow_base r b)

/-- The base is observed at the least rank. -/
instance HasRank.ownBase (b : B) : HasRank (ownBase b : IProp I B GF) Rank.zero :=
  HasRank.ownM_base b

/-- A family of ghost state that is the unit from `r` on fits at `r`. -/
theorem fits_ownGhost {f : (s : I) → GF (Carrier B GF s)} (hf : ∀ s, ¬s < r → f s = unit) :
    Fits r (ownGhost f) :=
  fits_ownM (livesBelow_ghost hf)

/-- Ghost state of rank `s` is observed first at its successor. -/
instance HasRank.ownAt (s : I) (a : GF (Carrier B GF s)) [e : RankEq (Rank.succ s) t] :
    HasRank (ownAt s a) t :=
  HasRank.ownM_point s a

end

end NoStepIndex

end

end
