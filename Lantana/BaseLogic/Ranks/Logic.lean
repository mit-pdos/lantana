/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.FUpd
public import Lantana.BaseLogic.Ranks.World
public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.InvTower.Registry
public import NoStepIndex.Model.InvTower.Invariants

/-! # The tower of worlds, a model of the logic

The propositions `NoStepIndex.IProp I (GRes G) F` of the tower whose base is the ghost resource
of the cameras `G` are a model of the logic of `Lantana.BaseLogic.Logic`: ownership of the ghost
state is ownership of the base, a name `(r, i)` has the local name `i`, and masked updates are
sound at a decoder chosen after a basic update. A `CoPset` mask names its local names at every
rank. The invariant state `InvGS GF` of a world interprets its labels; it is the decoder of the
development, so the fancy update of `IProp GF` is `DecGS.fupd` at it.
See `docs/program-logic.md`, §2.2. -/

@[expose] public noncomputable section

/-! ## The tower as a model of the logic -/

namespace Lantana
open Iris Iris.BI NoStepIndex ORA Ghost

universe u

namespace Tower

variable {I : Type u} [Rank I] {G : GSig.{u}} {F : Type u → Type u} [∀ X, UCMRA (F X)]

/-- Ownership of the ghost state of the tower is ownership of its base. -/
instance instGhostG : GhostG (NoStepIndex.IProp I (GRes G) F) G where
  ownG := ownBase
  ownG_op := ownOf_op
  ownG_valid := ownOf_valid
  ownG_ord_mono h := Pred.ownM_ord_mono ⟨h, ord_refl _⟩
  ownG_updateP h := (ownOf_updV (UpdateP.discrete_total.mp h)).trans
    (BIUpdate.mono (exists_mono fun _ => persistent_and_sep_mp))
  ownG_unit := ownOf_unit.2
  ownG_persistent := inferInstance

variable {U : Type u → Type u} [InvIn F U]

/-- The tower with its registry of invariants: a name `(r, i)` has the local name `i`, and admits
the labels of rank `r`. -/
instance instLogicG : LogicG (NoStepIndex.IProp I (GRes G) F) G (IName I) (Label I (GRes G) F U)
    where
  toGhostG := instGhostG
  toBUpdPure := inferInstance
  toBIPersistentlyForall := inferInstance
  toRegistry := instRegistry
  localName k := Pos.ofNat k.2
  localName_fresh c N l := by
    obtain ⟨i, hi, hN⟩ := Mask.localNames_fresh N (l.map Prod.snd)
    exact ⟨(c.1, i), fun h => hi (List.mem_map.mpr ⟨_, h, rfl⟩), hN, rfl⟩

/-- Masked updates of the tower are sound, at a decoder chosen after a basic update: the initial
world holds the pending cells and the enabled tokens beside the ghost resource. -/
instance instSoundG : SoundG (NoStepIndex.IProp I (GRes G) F) where
  fupd_soundness_dec_late hb h := fupd_soundness_dec_late_of_holds (initial_ownBase hb) h

end Tower

end Lantana

/-! ## `CoPset` masks over the names of the tower

Two masks with the same names are equal (`names_injective`); the names of a namespace `N` at the
rank `r` are `nspace r (localNames ↑N)`. -/

namespace Lantana
open Iris Iris.Std NoStepIndex Ghost

universe u

namespace Mask

variable {I : Type u} [Rank I] {G : GSig.{u}} {F : Type u → Type u} [∀ X, UCMRA (F X)]
  {U : Type u → Type u} [InvIn F U] {E E₁ E₂ : CoPset}

/-- The names of a mask in the tower: the names, at every rank, whose local name is in it. -/
theorem names_tower (E : CoPset) (k : IName I) :
    names (NoStepIndex.IProp I (GRes G) F) E k ↔ localNames E k.2 := .rfl

/-- Two masks with the same names are equal. -/
theorem names_injective [Inhabited I]
    (h : names (NoStepIndex.IProp I (GRes G) F) E₁ = names (NoStepIndex.IProp I (GRes G) F) E₂) :
    E₁ = E₂ :=
  CoPset.ext fun p => by
    have := congrFun h ((default : I), p.toNat - 1)
    simp only [names_tower, localNames, ofNat_toNat] at this
    exact this ▸ .rfl

/-- Two masks whose names are disjoint at some rank are disjoint. -/
theorem disjoint_of_names_rank {r : I}
    (h : ∀ i, names (NoStepIndex.IProp I (GRes G) F) E₁ (r, i) →
      names (NoStepIndex.IProp I (GRes G) F) E₂ (r, i) → False) :
    E₁ ## E₂ :=
  fun p ⟨h₁, h₂⟩ => h (p.toNat - 1)
    ((names_tower _ _).mpr (by simpa [localNames, ofNat_toNat] using h₁))
    ((names_tower _ _).mpr (by simpa [localNames, ofNat_toNat] using h₂))

/-! ### Namespaces at a rank -/

variable {r : I}

/-- The names of a mask at a rank are among its names. -/
theorem nspace_subset_names (h : E₁ ⊆ E₂) :
    NSet.Subset (nspace r (localNames E₁)) (names (NoStepIndex.IProp I (GRes G) F) E₂) :=
  fun _ hk => h _ hk.2

/-- The names of `E \ N` are those of `E` without the names of `N` at any rank. -/
theorem names_diff_subset (r : I) (E N : CoPset) :
    NSet.Subset (names (NoStepIndex.IProp I (GRes G) F) (E \ N))
      (NSet.diff (names (NoStepIndex.IProp I (GRes G) F) E) (nspace r (localNames N))) := by
  rw [names_diff]
  exact fun _ hk => ⟨hk.1, fun h => hk.2 h.2⟩

omit [Rank I] in
/-- The names of disjoint masks at any ranks are disjoint. -/
theorem nspace_disjoint (h : E₁ ## E₂) {s : I} :
    NSet.Disjoint (nspace r (localNames E₁)) (nspace s (localNames E₂)) :=
  fun _ h₁ h₂ => h _ ⟨h₁.2, h₂.2⟩

end Mask

end Lantana

/-! ## The invariant state of a world signature -/

namespace Lantana
open Iris NoStepIndex

universe u

export NoStepIndex (Carrier Stratified ReadsNative)

/-- The invariant state of a world signature: a stratified interpretation of the labels that
reads a native label as its lift. -/
class InvGS (GF : WorldSig.{u}) where
  /-- The interpretation of the labels. -/
  interp : (r : GF.I) → GF.U (Carrier (GRes GF.G) GF.F r) → IProp GF
  /-- The interpretation is stratified. -/
  [stratified : Stratified interp]
  /-- The interpretation reads a native label as its lift. -/
  [readsNative : ReadsNative interp]

attribute [instance] InvGS.stratified InvGS.readsNative

variable {GF : WorldSig.{u}}

/-- The decoder of the development, as the decoder of the logic. -/
instance InvGS.toDecGS [G : InvGS GF] : DecGS (IProp GF) GF.Labels :=
  ⟨dec G.interp⟩

end Lantana
