module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Ghost.Saved
public import NoStepIndex.Examples.Model.Ranks.Naturals

/-! # Worlds with several libraries of ghost state

The world of the tower is built over any ghost state `GF` (`docs/two-foundations.md` §2). A
library does not choose it: it asks for its own component (`GhostIn F GF`, or `InvIn GF U` for
invariants), and the world of a development is the product of the components of its libraries
(`GProd`), each found by instance search. The file builds worlds of one, two and three
components, allocates and opens an invariant that holds saved propositions and predicates, and
reads the rank and the namespace of its name off adequacy (`fupd_soundness`). The last two
sections take the labels of a family beside the native labels (`WithNative`), and then a decoder
chosen after a basic update, which reads those labels by the name of a saved proposition allocated
there (`fupd_soundness_of_holds`); the formulas as labels are in
`Examples/ProgramLogic/Formula/NativeLeaves.lean`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Ghost.Worlds
open Iris Iris.BI Iris.ProofMode ORA Pred

universe u v

/-! ## The world of invariants -/

/-- The world over the ghost state of invariants alone is a base and, at every rank, a cell of
labels for every name. -/
example (I : Type u) [Rank I] (B : Type v) [UCMRA B] (U : Type (max u v) → Type (max u v)) :
    World I B (Over U RegF) = (B × ((r : I) → Name → Cell (LabelAt B (Over U RegF) U r))) := rfl

/-- That world has invariants, over the labels `U`. -/
example (U : Type → Type) : InvIn (Over U RegF) U := inferInstance

/-! ## Two components: invariants and saved propositions -/

/-- The ghost state of a world with invariants and saved propositions, with native labels only. -/
abbrev TwoGF : Type → Type := GProd (Over NativeOnly RegF) (GNamed (Over NativeOnly SavedF))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev TwoProp : Type := IProp Nat Unit TwoGF

example : ∀ X, UCMRA (TwoGF X) := inferInstance
example : InvIn TwoGF NativeOnly := inferInstance
example : NativeLabel NativeOnly := inferInstance
example : GhostIn (Over NativeOnly RegF) TwoGF := inferInstance
example : GhostIn (GNamed (Over NativeOnly SavedF)) TwoGF := inferInstance

/-- The components are found on either side of a product. -/
example (U : Type → Type) : InvIn (GProd (GNamed (Over U SavedF)) (Over U RegF)) U :=
  inferInstance

/-- A saved proposition of rank `0`. -/
example : ⊢ (|==> ∃ γ, savedProp nativeOnlyInterp 0 γ iprop(⌜1 = 1⌝) : TwoProp) :=
  savedProp_alloc (storable_of_fits (fits_pure 0 _))

/-- Agreement of saved propositions is equality, with no later. -/
example (γ : GName) (P Q : TwoProp) :
    savedProp nativeOnlyInterp 0 γ P ∗ savedProp nativeOnlyInterp 0 γ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- Ghost state of rank `1` holds a saved proposition of rank `0` and gives it back exactly. -/
example (γ : GName) (P : TwoProp) :
    nativeOnlyInterp 1 (repr 1 (savedProp nativeOnlyInterp 0 γ P)) =
      savedProp nativeOnlyInterp 0 γ P :=
  ReadsNative.read_repr (D := nativeOnlyInterp) (fits_savedProp Nat.zero_lt_one)

/-- A saved proposition of rank `1` that holds a saved proposition of rank `0`. -/
example (γ : GName) (P : TwoProp) :
    ⊢ (|==> ∃ γ', savedProp nativeOnlyInterp 1 γ' (savedProp nativeOnlyInterp 0 γ P) : TwoProp) :=
  savedProp_alloc (storable_of_fits (fits_savedProp Nat.zero_lt_one))

/-- Allocate a saved proposition of rank `0`, put it in an invariant of rank `1`, open and close
the invariant, and read off through adequacy that its name is an even name of rank `1`. -/
example : ∃ k : IName Nat, k.1 = 1 ∧ k.2 % 2 = 0 := by
  refine fupd_soundness (S := below 2) (d := dec (GF := TwoGF) nativeOnlyInterp) (b := ())
    trivial ?_
  iintro _
  imod savedProp_alloc_native (D := nativeOnlyInterp) (P := (iprop(⌜1 = 1⌝) : TwoProp))
    with ⟨%γ, #Hs⟩
  imod invP_alloc (N := fun i => i % 2 = 0)
    (P := savedProp nativeOnlyInterp Rank.zero γ (iprop(⌜1 = 1⌝) : TwoProp))
    Ranks.Naturals.infinite_even (nspace_subset_below (by decide)) $$ [] with #Hinv
  · iexact Hs
  imod invP_acc (nspace_subset_below (by decide))
    (nspace_subset_below (by decide)) $$ Hinv with ⟨Hs', Hclose⟩
  ihave %_ := savedProp_agree $$ [Hs']
  · isplitl []
    · iexact Hs
    · iexact Hs'
  imod Hclose $$ Hs'
  icases invAt_name $$ Hinv with ⟨%k, %hk⟩
  imodintro
  ipureintro
  exact ⟨k, hk⟩

/-! ## Three components: invariants, saved propositions and saved predicates -/

/-- The ghost state of a world with invariants, saved propositions and saved predicates over
`Nat`, with native labels only. -/
abbrev ThreeGF : Type → Type :=
  GProd (Over NativeOnly RegF)
    (GProd (GNamed (Over NativeOnly SavedF)) (GNamed (Over (FunLabels Nat NativeOnly) SavedF)))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev ThreeProp : Type := IProp Nat Unit ThreeGF

example : ∀ X, UCMRA (ThreeGF X) := inferInstance
example : InvIn ThreeGF NativeOnly := inferInstance
example : GhostIn (GNamed (Over NativeOnly SavedF)) ThreeGF := inferInstance
example : GhostIn (GNamed (Over (FunLabels Nat NativeOnly) SavedF)) ThreeGF := inferInstance

/-- Put a saved proposition and a saved predicate in one invariant of rank `1`, open and close
it, and read off through adequacy that its name has rank `1`. -/
example : ∃ k : IName Nat, k.1 = 1 := by
  refine fupd_soundness (S := below 2) (d := dec (GF := ThreeGF) nativeOnlyInterp) (b := ())
    trivial ?_
  iintro _
  imod savedProp_alloc_native (D := nativeOnlyInterp) (P := (iprop(⌜1 = 1⌝) : ThreeProp))
    with ⟨%γ, #Hs⟩
  imod savedPred_alloc (D := nativeOnlyInterp) (r := 0)
    (Φ := fun n : Nat => (iprop(⌜n < 5⌝) : ThreeProp))
    (fun _ => storable_of_fits (fits_pure 0 _)) with ⟨%δ, #Hp⟩
  imod invP_alloc (N := fun _ => True)
    (P := iprop(savedProp nativeOnlyInterp Rank.zero γ (iprop(⌜1 = 1⌝) : ThreeProp) ∗
      savedPred nativeOnlyInterp 0 δ fun n : Nat => (iprop(⌜n < 5⌝) : ThreeProp)))
    PredInfinite.true (nspace_subset_below (by decide)) $$ [] with #Hinv
  · isplitl []
    · iexact Hs
    · iexact Hp
  imod invP_acc (nspace_subset_below (by decide))
    (nspace_subset_below (by decide)) $$ Hinv with ⟨⟨Hs', Hp'⟩, Hclose⟩
  ihave %_ := savedProp_agree $$ [Hs']
  · isplitl []
    · iexact Hs
    · iexact Hs'
  ihave %_ := savedPred_agree $$ [Hp']
  · isplitl []
    · iexact Hp
    · iexact Hp'
  imod Hclose $$ [Hs' Hp']
  · isplitl [Hs']
    · iexact Hs'
    · iexact Hp'
  icases invAt_name $$ Hinv with ⟨%k, %hk⟩
  imodintro
  ipureintro
  exact ⟨k, hk.1⟩

/-! ## Native labels beside a family of labels -/

/-- The labels and the components of the adapter are the sums, by definition. -/
example {I : Type u} [Rank I] (B : Type v) [UCMRA B] (GF U' : Type (max u v) → Type (max u v))
    [∀ X, UCMRA (GF X)] (r : I) :
    LabelAt B GF (WithNative U') r = (Carrier B GF r ⊕ U' (Carrier B GF r)) := rfl

example (U' F : Type u → Type u) (X : Type u) : Over (WithNative U') F X = F (X ⊕ U' X) := rfl

/-- Two labels, besides the native ones. -/
abbrev BoolU : Type → Type := fun _ => Bool

/-- The ghost state of a world with invariants and saved propositions over `WithNative BoolU`. -/
abbrev SumGF : Type → Type :=
  GProd (Over (WithNative BoolU) RegF) (GNamed (Over (WithNative BoolU) SavedF))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev SumProp : Type := IProp Nat Unit SumGF

example : InvIn SumGF (WithNative BoolU) := inferInstance
example : GhostIn (GNamed (Over (WithNative BoolU) SavedF)) SumGF := inferInstance

/-- The interpretation of the labels of `BoolU`: `x` reads as `x = true`. -/
def boolInterp (r : Nat) (x : LabelAt Unit SumGF BoolU r) : SumProp := iprop(⌜x = true⌝)

instance boolInterp_stratified : Stratified boolInterp := ⟨fun _ _ => fits_pure _ _⟩

example : Stratified (WithNative.extend boolInterp) := inferInstance
example : ReadsNative (WithNative.extend boolInterp) := inferInstance

/-- A local bound on the labels of `BoolU` bounds the extension. -/
example (b : Nat) : DecBelow (dec (WithNative.extend boolInterp)) b :=
  DecBelow.extend_of_fits fun _ _ _ => fits_pure _ _

/-- Allocate an invariant at a label of `BoolU` and one with a native body, open and close
both, and read off through adequacy that the name of the first has rank `0`. -/
example : ∃ k : IName Nat, k.1 = 0 := by
  refine fupd_soundness (S := below 1) (d := dec (WithNative.extend boolInterp)) (b := ()) trivial
    ?_
  iintro _
  imod invAt_alloc (N := fun i => i % 2 = 0) (r := 0) (.inr true) Ranks.Naturals.infinite_even
    (nspace_subset_below (by decide)) $$ [] with #Hu
  · simp only [WithNative.extend_inr, boolInterp]; ipureintro; trivial
  imod invP_alloc (N := fun _ => True) (P := (iprop(⌜1 = 1⌝) : SumProp))
    PredInfinite.true (nspace_subset_below (by decide)) $$ [] with #Hp
  · ipureintro; rfl
  imod invAt_acc (.inr true) (nspace_subset_below (by decide))
    (nspace_subset_below (by decide)) $$ Hu with ⟨Hb, Hclose⟩
  imod Hclose $$ Hb
  imod invP_acc (nspace_subset_below (by decide)) (nspace_subset_below (by decide)) $$ Hp
    with ⟨H1, Hclose⟩
  imod Hclose $$ H1
  icases invAt_name $$ Hu with ⟨%k, %hk⟩
  imodintro
  ipureintro
  exact ⟨k, hk.1⟩

/-! ## The decoder chosen after a basic update -/

/-- The interpretation that reads every label of `BoolU` as the saved proposition `⌜1 = 1⌝` of
rank `0` under the name `γ`. -/
def savedInterp (γ : GName) (r : Nat) (_ : LabelAt Unit SumGF BoolU r) : SumProp :=
  savedProp (WithNative.extend boolInterp) Rank.zero γ iprop(⌜1 = 1⌝)

/-- Allocate a saved proposition, then take the decoder that reads the labels of `BoolU` as it,
allocate an invariant at such a label, open and close it, and read off through adequacy that its
name has rank `0`. -/
example : ∃ k : IName Nat, k.1 = 0 := by
  refine fupd_soundness_of_holds (S := below 1) (E := below 1) (P := (ownBase () : SumProp))
    (initial_ownBase trivial) ?_
  iintro _
  imod savedProp_alloc_native (D := WithNative.extend boolInterp)
    (P := (iprop(⌜1 = 1⌝) : SumProp)) with ⟨%γ, #Hs⟩
  imodintro
  iexists dec (WithNative.extend (savedInterp γ))
  imod invAt_alloc (N := fun _ => True) (r := 0) (.inr true) PredInfinite.true
    (nspace_subset_below (by decide)) $$ [] with #Hu
  · simp only [WithNative.extend_inr, savedInterp]; iexact Hs
  imod invAt_acc (.inr true) (nspace_subset_below (by decide))
    (nspace_subset_below (by decide)) $$ Hu with ⟨Hb, Hclose⟩
  imod Hclose $$ Hb
  icases invAt_name $$ Hu with ⟨%k, %hk⟩
  imodintro
  ipureintro
  exact ⟨k, hk.1⟩

end Ghost.Worlds
end NoStepIndex

end
