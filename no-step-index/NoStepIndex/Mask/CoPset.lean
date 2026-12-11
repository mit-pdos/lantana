/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Tower.Invariants
public import Iris.Std.Namespaces

/-! # `CoPset` masks over the names of the tower

A local name `i` is coded by the positive `Pos.ofNat i`, a bijection (`Mask.ofNat_toNat`).
`Mask.localNames E` is the set of local names coded in the `CoPset` `E`, and `Mask.names E` the
names of the tower, at every rank, whose local name is in `E`; `Mask.names` turns `∪`, `\`, `∅`,
`⊤`, `⊆` and `##` into the operations of `NSet`. The names of a namespace `N` at the rank `r` are
`nspace r (localNames ↑N)`, and outside any list there is a fresh one (`localNames_fresh`). -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.Std

universe u

namespace Mask

/-- Every positive codes a local name: `Pos.ofNat` is onto. -/
theorem ofNat_toNat (p : Pos) : Pos.ofNat (p.toNat - 1) = p :=
  Pos.Pos_toNat_inj <| by rw [Pos.toNat_ofNat]; have := Pos.Pos_toNat_pos p; omega

/-- The local names coded in `E`. -/
def localNames (E : CoPset) : Name → Prop := fun i => Pos.ofNat i ∈ E

/-- The names of the tower, at every rank, whose local name is in `E`. -/
def names {I : Type u} (E : CoPset) : NSet (IName I) := fun k => localNames E k.2

variable {I : Type u} {E E₁ E₂ : CoPset}

@[simp] theorem names_apply (k : IName I) : names E k ↔ Pos.ofNat k.2 ∈ E := .rfl

theorem names_union (E₁ E₂ : CoPset) :
    names (I := I) (E₁ ∪ E₂) = NSet.union (names E₁) (names E₂) :=
  NSet.ext fun _ => CoPset.in_union

theorem names_diff (E₁ E₂ : CoPset) :
    names (I := I) (E₁ \ E₂) = NSet.diff (names E₁) (names E₂) :=
  NSet.ext fun _ => CoPset.in_diff

theorem names_empty : names (I := I) (∅ : CoPset) = NSet.empty :=
  NSet.ext fun _ => ⟨fun h => CoPset.mem_empty h, False.elim⟩

theorem names_top : names (I := I) (⊤ : CoPset) = NSet.univ :=
  NSet.ext fun _ => ⟨fun _ => trivial, fun _ => CoPset.mem_full⟩

theorem names_subset (h : E₁ ⊆ E₂) : NSet.Subset (names (I := I) E₁) (names E₂) :=
  fun _ hk => h _ hk

theorem names_disjoint (h : E₁ ## E₂) : NSet.Disjoint (names (I := I) E₁) (names E₂) :=
  fun _ h₁ h₂ => h _ ⟨h₁, h₂⟩

/-- Two masks with the same names are equal. -/
theorem names_injective [Inhabited I] (h : names (I := I) E₁ = names E₂) : E₁ = E₂ :=
  CoPset.ext fun p => by
    have := congrFun h (default, p.toNat - 1)
    simp only [names, localNames, ofNat_toNat] at this
    exact this ▸ .rfl

/-- Two masks whose names are disjoint at some rank are disjoint. -/
theorem disjoint_of_names_rank {r : I} (h : ∀ i, names E₁ (r, i) → names E₂ (r, i) → False) :
    E₁ ## E₂ :=
  fun p ⟨h₁, h₂⟩ => h (p.toNat - 1) (by simpa [ofNat_toNat] using h₁)
    (by simpa [ofNat_toNat] using h₂)

/-! ## Namespaces at a rank -/

variable {r : I}

/-- The names of a mask at a rank are among its names. -/
theorem nspace_subset_names (h : E₁ ⊆ E₂) :
    NSet.Subset (nspace r (localNames E₁)) (names E₂) :=
  fun _ hk => h _ hk.2

/-- The names of `E \ N` are those of `E` without the names of `N` at any rank. -/
theorem names_diff_subset (r : I) (E N : CoPset) :
    NSet.Subset (names (E \ N)) (NSet.diff (names E) (nspace r (localNames N))) := by
  rw [names_diff]
  exact fun _ hk => ⟨hk.1, fun h => hk.2 h.2⟩

/-- The names of disjoint masks at any ranks are disjoint. -/
theorem nspace_disjoint (h : E₁ ## E₂) {s : I} :
    NSet.Disjoint (nspace r (localNames E₁)) (nspace s (localNames E₂)) :=
  nspace_disjoint_of_disjoint fun _ h₁ h₂ => h _ ⟨h₁, h₂⟩

/-- A namespace has a local name outside any finite list. -/
theorem localNames_fresh (N : Namespace) (l : List Name) : ∃ i, i ∉ l ∧ localNames ↑N i := by
  obtain ⟨p, hpN, hpl⟩ := LawfulSet.not_finite_infinite.mp (nclose_infinite N) (l.map Pos.ofNat)
  refine ⟨p.toNat - 1, fun hl => hpl ?_, ?_⟩
  · exact ofNat_toNat p ▸ List.mem_map_of_mem hl
  · change Pos.ofNat (p.toNat - 1) ∈ (↑N : CoPset)
    rw [ofNat_toNat]; exact hpN

end Mask

end NoStepIndex
