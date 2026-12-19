module

public import NoStepIndex.Model.Ghost.Saved

/-! # Storage, by rank alone

Stratification on its own, with no invariant and no knowledge (`docs/two-foundations.md` §2). A
rank `r` stores the image of the interpretation of its labels (`Storable`); this file takes three
families of labels. Natively, with native labels only, a rank stores exactly what fits at it,
which the client chooses and the library never sees; the receipt of a save at `r` observes the
ghost state of rank `r` and is stored one rank up. By a label of a family with no native label, a
fresh ghost name of rank `r` saves a proposition about the cell that saves it; that proposition
does not fit at `r`, so only such a label can hold it. A family with no label stores nothing, not
even `True`: native storage is a capability of a family, not of the model.

Main statements: `receipt_rank`, `save_twice`, `exists_savedProp_self`, `not_fits_selfInterp`,
`not_storable_emptyInterp`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Foundations.Storage
open Iris Iris.BI

universe w u v

/-! ## Natively, with native labels only -/

section Native
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] [GhostIn (GNamed (Over NativeOnly SavedF)) GF] {r : I} {P : IProp I B GF}

/-- A receipt is stored one rank up: the receipt of a label saved under a ghost name of rank
`r` is not stored at `r`, since it observes the ghost state of rank `r`; it is stored at
`Rank.succ r`. -/
theorem receipt_rank (γ : GName) (x : LabelAt B GF NativeOnly r) :
    ¬Storable nativeOnlyInterp r (saved r γ .discard x : IProp I B GF) ∧
      Storable nativeOnlyInterp (Rank.succ r) (saved r γ .discard x : IProp I B GF) :=
  ⟨fun h => not_fits_saved DFrac.valid_discard γ x (storable_nativeOnlyInterp_iff.mp h),
    storable_of_fits (fits_saved (Rank.lt_succ r) γ .discard x)⟩

/-- Save a proposition, then save its receipt: any proposition `P` that fits at `r` is saved
under a ghost name `γ` of rank `r`, and the receipt `savedProp nativeOnlyInterp r γ .discard P`
under a ghost name `γ'` of rank `Rank.succ r`. -/
theorem save_twice (hP : Fits r P) :
    ⊢ |==> ∃ γ γ', savedProp nativeOnlyInterp r γ .discard P ∗
      savedProp nativeOnlyInterp (Rank.succ r) γ' .discard
        (savedProp nativeOnlyInterp r γ .discard P) := by
  imod savedProp_alloc (storable_nativeOnlyInterp_iff.mpr hP) .discard DFrac.valid_discard
    with ⟨%γ, H⟩
  imod savedProp_alloc (storable_of_fits (D := nativeOnlyInterp) (fits_savedProp (Rank.lt_succ r)))
    .discard DFrac.valid_discard with ⟨%γ', H'⟩
  imodintro
  iexists γ, γ'
  iframe H H'

end Native

/-! ## By a label: a saved proposition about the cell that saves it -/

section Label
open ORA Pred
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The labels of this section: a label is a ghost name, and there is no native label. -/
abbrev SelfU : Type w → Type w := fun _ => ULift GName

variable [GhostIn (GNamed (Over SelfU.{max u v} SavedF)) GF]

/-- The interpretation of the label `γ`: the ghost name `γ` holds the label `γ`. -/
def selfInterp (r : I) (x : LabelAt B GF SelfU.{max u v} r) : IProp I B GF :=
  saved r x.down .discard x

/-- The interpretation speaks of the ghost state of rank `r`, and of no rank above. -/
instance selfInterp_stratified : Stratified (selfInterp (I := I) (B := B) (GF := GF)) :=
  ⟨fun r _ => fits_saved (Rank.lt_succ r) _ _ _⟩

/-- A cell of rank `r` that holds a proposition about itself: the proposition says that the
cell holds its label. -/
theorem exists_savedProp_self (r : I) :
    ⊢ (|==> ∃ γ, savedProp selfInterp r γ .discard (selfInterp r ⟨γ⟩) : IProp I B GF) := by
  refine (saved_alloc_dep (U := SelfU.{max u v}) (r := r) (fun γ => ⟨γ⟩) .discard
    DFrac.valid_discard).trans
    (BIUpdate.mono (exists_mono fun γ => ?_))
  exact exists_intro_trans ⟨γ⟩ (and_intro (pure_intro rfl) .rfl)

/-- Agreement holds for a family with no native label. -/
example (r : I) (γ : GName) (P Q : IProp I B GF) :
    savedProp selfInterp r γ .discard P ∗ savedProp selfInterp r γ .discard Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- That proposition does not fit at `r`: no cell of rank `r` stores it natively. -/
theorem not_fits_selfInterp (r : I) (γ : GName) : ¬Fits r (selfInterp r ⟨γ⟩ : IProp I B GF) :=
  not_fits_saved DFrac.valid_discard γ _

end Label

/-! ## No label: nothing is stored -/

section Empty
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {r : I}

/-- The family with no label. -/
abbrev EmptyU : Type w → Type w := fun _ => PEmpty

/-- The interpretation of no label. -/
def emptyInterp (r : I) (x : LabelAt B GF EmptyU.{max u v} r) : IProp I B GF := nomatch x

instance emptyInterp_stratified : Stratified (emptyInterp (I := I) (B := B) (GF := GF)) :=
  ⟨fun _ x => nomatch x⟩

/-- With no label a rank stores nothing, though the interpretation is stratified. -/
theorem not_storable_emptyInterp (P : IProp I B GF) : ¬Storable emptyInterp r P :=
  fun ⟨x, _⟩ => nomatch x

/-- Not even `True`, which fits at every rank. -/
example :
    Fits r (iprop(True) : IProp I B GF) ∧ ¬Storable emptyInterp r (iprop(True) : IProp I B GF) :=
  ⟨fits_true r, not_storable_emptyInterp _⟩

end Empty

end Tests.Model.Foundations.Storage
end NoStepIndex

end
