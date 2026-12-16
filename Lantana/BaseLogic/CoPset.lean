/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Logic

/-! # `CoPset` masks over the names of a registry

A local name `i : Nat` is coded by the positive `Pos.ofNat i`, a bijection (`Mask.ofNat_toNat`);
`Mask.localNames E` is the set of local names coded in the `CoPset` `E`, and outside any list a
namespace has one (`localNames_fresh`). `Mask.names E` is the set of names of the registry of
`MaskG PROP Nm K` whose local name is in `E`; it turns `∪`, `\`, `∅`, `⊤`, `⊆` and `##` into the
operations of `NSet`. -/

@[expose] public section

namespace Lantana
open Iris Iris.Std NoStepIndex

namespace Mask

/-- Every positive codes a local name: `Pos.ofNat` is onto. -/
theorem ofNat_toNat (p : Pos) : Pos.ofNat (p.toNat - 1) = p :=
  Pos.Pos_toNat_inj <| by rw [Pos.toNat_ofNat]; have := Pos.Pos_toNat_pos p; omega

/-- The local names coded in `E`. -/
def localNames (E : CoPset) : NSet Nat := fun i => Pos.ofNat i ∈ E

/-- A namespace has a local name outside any finite list. -/
theorem localNames_fresh (N : Namespace) (l : List Nat) : ∃ i, i ∉ l ∧ localNames ↑N i := by
  obtain ⟨p, hpN, hpl⟩ := LawfulSet.not_finite_infinite.mp (nclose_infinite N) (l.map Pos.ofNat)
  refine ⟨p.toNat - 1, fun hl => hpl ?_, ?_⟩
  · exact ofNat_toNat p ▸ List.mem_map_of_mem hl
  · change Pos.ofNat (p.toNat - 1) ∈ (↑N : CoPset)
    rw [ofNat_toNat]; exact hpN

section
variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Nm K : Type _} [MaskG PROP Nm K]

variable (PROP) in
/-- The names of the registry whose local name is in `E`. -/
def names (E : CoPset) : NSet Nm := fun k => MaskG.localName (PROP := PROP) k ∈ E

variable {E E₁ E₂ : CoPset}

@[simp] theorem names_apply (k : Nm) : names PROP E k ↔ MaskG.localName (PROP := PROP) k ∈ E :=
  .rfl

theorem names_union (E₁ E₂ : CoPset) :
    names PROP (E₁ ∪ E₂) = NSet.union (names PROP E₁) (names PROP E₂) :=
  NSet.ext fun _ => CoPset.in_union

theorem names_diff (E₁ E₂ : CoPset) :
    names PROP (E₁ \ E₂) = NSet.diff (names PROP E₁) (names PROP E₂) :=
  NSet.ext fun _ => CoPset.in_diff

theorem names_empty : names PROP (∅ : CoPset) = NSet.empty :=
  NSet.ext fun _ => ⟨fun h => CoPset.mem_empty h, False.elim⟩

theorem names_top : names PROP (⊤ : CoPset) = NSet.univ :=
  NSet.ext fun _ => ⟨fun _ => trivial, fun _ => CoPset.mem_full⟩

theorem names_subset (h : E₁ ⊆ E₂) : NSet.Subset (names PROP E₁) (names PROP E₂) :=
  fun _ hk => h _ hk

theorem names_disjoint (h : E₁ ## E₂) : NSet.Disjoint (names PROP E₁) (names PROP E₂) :=
  fun _ h₁ h₂ => h _ ⟨h₁, h₂⟩

end

end Mask

end Lantana
