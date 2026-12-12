/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Logic
public import NoStepIndex.Model.InvTower.Invariants

/-! # `CoPset` masks over the names of the tower

In the tower, the names of a mask are its local names at every rank (`Mask.names_tower`): two
masks with the same names are equal (`names_injective`), and masks whose names are disjoint at
one rank are disjoint (`disjoint_of_names_rank`). The names of a namespace `N` at the rank `r`
are `nspace r (localNames ↑N)` (`nspace_subset_names`, `names_diff_subset`,
`nspace_disjoint`). -/

@[expose] public section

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

/-! ## Namespaces at a rank -/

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
