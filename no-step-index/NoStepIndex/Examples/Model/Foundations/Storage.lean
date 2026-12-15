module

public import NoStepIndex.Model.Ghost.Saved

/-! # Storage, by rank alone

Stratification on its own, with no invariant and no knowledge (`docs/two-foundations.md` §2). A
rank `r` stores the propositions that fit at `r` and the meanings of its names (`storable_iff`,
`Model/Ghost/Labels.lean`); this file takes both routes. Natively, with no names, a rank stores
exactly what fits at it, which the client chooses and the library never sees; the receipt of a
save at `r` observes the ghost state of rank `r` and is stored one rank up. By a name, a fresh
ghost name of rank `r` saves a proposition about the cell that saves it; that proposition does
not fit at `r`, so only a name can hold it.

Main statements: `receipt_rank`, `save_twice`, `exists_savedProp_self`, `not_fits_selfD`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Foundations.Storage
open Iris Iris.BI

universe w u v

/-! ## Natively, with no names -/

section Native
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] [GhostIn (GNamed (Over NoNames SavedF)) GF] {r : I} {P : IProp I B GF}

/-- A receipt is stored one rank up: the receipt of a label saved under a ghost name of rank
`r` is not stored at `r`, since it observes the ghost state of rank `r`; it is stored at
`Rank.succ r`. -/
theorem receipt_rank (γ : GName) (c : LabelAt B GF NoNames r) :
    ¬Storable noNamesDec r (saved r γ c : IProp I B GF) ∧
      Storable noNamesDec (Rank.succ r) (saved r γ c : IProp I B GF) :=
  ⟨fun h => not_fits_saved γ c (native_exact.mp h),
    storable_of_fits (fits_saved (Rank.lt_succ r) γ c)⟩

/-- Save a proposition, then save its receipt: any proposition `P` that fits at `r` is saved
under a ghost name `γ` of rank `r`, and the receipt `savedProp noNamesDec r γ P` under a ghost
name `γ'` of rank `Rank.succ r`. -/
theorem save_twice (hP : Fits r P) :
    ⊢ |==> ∃ γ γ', savedProp noNamesDec r γ P ∗
      savedProp noNamesDec (Rank.succ r) γ' (savedProp noNamesDec r γ P) := by
  imod savedProp_alloc (native_exact.mpr hP) with ⟨%γ, H⟩
  imod savedProp_alloc (storable_of_fits (fits_savedProp (Rank.lt_succ r))) with ⟨%γ', H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

end Native

/-! ## By a name: a saved proposition about the cell that saves it -/

section Name
open ORA Pred
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The names of this section: a name is a ghost name. -/
abbrev SelfU : Type w → Type w := fun _ => ULift GName

variable [GhostIn (GNamed (Over SelfU.{max u v} SavedF)) GF]

/-- The meaning of the name `γ`: the ghost name `γ` holds the name `γ`. -/
def selfD (r : I) (u : SelfU.{max u v} (Carrier B GF r)) : IProp I B GF :=
  saved (U := SelfU.{max u v}) r u.down (.inr u)

/-- The interpretation speaks of the ghost state of rank `r`, and of no rank above. -/
instance stratified_selfD : Stratified (selfD (I := I) (B := B) (GF := GF)) :=
  ⟨fun r _ => fits_saved (Rank.lt_succ r) _ _⟩

/-- A cell of rank `r` that holds a proposition about itself: the proposition says that the
cell holds its name. -/
theorem exists_savedProp_self (r : I) :
    ⊢ (|==> ∃ γ, savedProp selfD r γ (selfD r ⟨γ⟩) : IProp I B GF) := by
  refine (saved_alloc_dep (U := SelfU.{max u v}) (r := r) fun γ => .inr ⟨γ⟩).trans
    (BIUpdate.mono (exists_mono fun γ => ?_))
  exact exists_intro_trans (.inr ⟨γ⟩) (and_intro (pure_intro rfl) .rfl)

/-- That proposition does not fit at `r`: no cell of rank `r` stores it natively. -/
theorem not_fits_selfD (r : I) (γ : GName) : ¬Fits r (selfD r ⟨γ⟩ : IProp I B GF) :=
  not_fits_saved γ _

end Name

end Foundations.Storage
end NoStepIndex

end

end
