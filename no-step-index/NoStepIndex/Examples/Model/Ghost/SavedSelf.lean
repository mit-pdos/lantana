module

public import NoStepIndex.Model.Saved.Saved

/-! # A saved proposition about the cell that saves it

A saved proposition (`NoStepIndex/Model/Saved/Saved.lean`) is held by a label: a proposition of
lower rank, or a name that an interpretation reads. A name may mean a proposition about the
ghost state of its own rank, and so about the very cell that saves it.

* The names of the signature `SelfU` are ghost names. The meaning `selfD r γ` of the name `γ` of
  rank `r` is that the ghost name `γ` of rank `r` holds the name `γ`. It speaks of the ghost
  state of rank `r` and of no rank above, so the interpretation is stratified
  (`stratified_selfD`).
* A fresh ghost name `γ` of rank `r` is allocated whose saved proposition is `selfD r γ`, a
  proposition about the cell that saves it (`exists_savedProp_self`). The label depends on the
  name allocated (`saved_alloc_dep`).
* That proposition does not fit at `r` (`not_fits_selfD`): no cell of rank `r` can store it as a
  proposition of lower rank, and it is held by a name. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace SavedSelf
open Iris Iris.BI ORA Pred

universe w u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The names of this example: a name is a ghost name. -/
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

end SavedSelf
end NoStepIndex

end

end
