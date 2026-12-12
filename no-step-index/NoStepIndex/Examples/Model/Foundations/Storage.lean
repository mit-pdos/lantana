module

public import NoStepIndex.Model.Saved.Saved

/-! # Exact storage, by rank alone

Stratification on its own, with no name, no invariant and no knowledge. There is one type of
propositions, and the rank bounds the ghost state a proposition can observe. With no names
(`noLabelDec`), a rank `r` stores exactly the propositions that fit at `r` (`native_exact`,
`NoStepIndex/Model/Ghost/Labels.lean`): what is stored is the proposition itself, which the client
chooses and the library never sees.

* `receipt_rank`: the receipt `saved r γ c` of a label saved under a ghost name of rank `r`
  observes the ghost state of rank `r`, the cell it names. It is not stored at `r`, and it is
  stored at `Rank.succ r`.
* `save_twice`: save any proposition `P` that fits at `r`, then save the receipt of that first
  save at `Rank.succ r`. Both receipts are kept. The second save stores a proposition about the
  ghost state of the first, as data: this is what the tower of ranks is for, before any
  proposition refers to itself. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Foundations.Storage
open Iris Iris.BI

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] [GhostIn (GNamed (Over NoLabels SavedF)) GF] {r : I} {P : IProp I B GF}

/-- **A receipt is stored one rank up.** The receipt of a label saved under a ghost name of rank
`r` is not stored at `r`, since it observes the ghost state of rank `r`; it is stored at
`Rank.succ r`. -/
theorem receipt_rank (γ : GName) (c : LabelAt B GF NoLabels r) :
    ¬Storable noLabelDec r (saved r γ c : IProp I B GF) ∧
      Storable noLabelDec (Rank.succ r) (saved r γ c : IProp I B GF) :=
  ⟨fun h => not_fits_saved γ c (native_exact.mp h),
    storable_of_fits (fits_saved (Rank.lt_succ r) γ c)⟩

/-- **Save a proposition, then save its receipt.** Any proposition `P` that fits at `r` is saved
under a ghost name `γ` of rank `r`, and the receipt `savedProp noLabelDec r γ P` under a ghost
name `γ'` of rank `Rank.succ r`. -/
theorem save_twice (hP : Fits r P) :
    ⊢ |==> ∃ γ γ', savedProp noLabelDec r γ P ∗
      savedProp noLabelDec (Rank.succ r) γ' (savedProp noLabelDec r γ P) := by
  imod savedProp_alloc (native_exact.mpr hP) with ⟨%γ, H⟩
  imod savedProp_alloc (storable_of_fits (fits_savedProp (Rank.lt_succ r))) with ⟨%γ', H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

end Foundations.Storage
end NoStepIndex

end

end
