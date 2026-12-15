import NoStepIndex.Model.InvTower.Invariants
import NoStepIndex.Model.Ghost.Saved

/-! # Worlds with several libraries of ghost state

The world of the tower is built over any ghost state `GF` (`docs/two-foundations.md` §2). A
library does not choose it: it asks for its own component (`GhostIn F GF`, or `InvIn GF U` for
invariants), and the world of a development is the product of the components of its libraries
(`GProd`), each found by instance search. The file builds worlds of one, two and three
components, allocates and opens an invariant that holds saved propositions and predicates, and
reads the rank and the namespace of its name off adequacy (`fupd_soundness`). The last section
takes the labels of a family beside the native labels (`WithNative`); the formulas as labels are
in `Examples/ProgramLogic/Formula/NativeLeaves.lean`. -/

noncomputable section

namespace NoStepIndex
namespace Ghost.Worlds
open Iris Iris.BI Iris.ProofMode ORA Pred

universe u v

/-! ## The world of invariants -/

/-- The world over the ghost state of invariants alone is a base and, at every rank, a cell of
labels for every name. -/
example (I : Type u) [Rank I] (B : Type v) (U : Type (max u v) → Type (max u v)) :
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
example : ⊢ (|==> ∃ γ, savedProp nativeOnlyDec 0 γ iprop(⌜1 = 1⌝) : TwoProp) :=
  savedProp_alloc (storable_of_fits (fits_pure 0 _))

/-- Agreement of saved propositions is equality, with no later. -/
example (γ : GName) (P Q : TwoProp) :
    savedProp nativeOnlyDec 0 γ P ∗ savedProp nativeOnlyDec 0 γ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- Ghost state of rank `1` holds a saved proposition of rank `0` and gives it back exactly. -/
example (γ : GName) (P : TwoProp) :
    dec nativeOnlyDec ⟨1, repr 1 (savedProp nativeOnlyDec 0 γ P)⟩ = savedProp nativeOnlyDec 0 γ P :=
  dec_native (fits_savedProp Nat.zero_lt_one)

/-- A saved proposition of rank `1` that holds a saved proposition of rank `0`. -/
example (γ : GName) (P : TwoProp) :
    ⊢ (|==> ∃ γ', savedProp nativeOnlyDec 1 γ' (savedProp nativeOnlyDec 0 γ P) : TwoProp) :=
  savedProp_alloc (storable_of_fits (fits_savedProp Nat.zero_lt_one))

/-- Allocate a saved proposition of rank `0`, put it in an invariant of rank `1`, open and close
the invariant, and read off through adequacy that its name is an even name of rank `1`. -/
example : ∃ k : IName Nat, k.1 = 1 ∧ k.2 % 2 = 0 := by
  refine fupd_soundness (S := below 2) (d := dec (GF := TwoGF) nativeOnlyDec) (b := ()) trivial ?_
  iintro _
  imod savedProp_alloc_native (D := nativeOnlyDec) (P := (iprop(⌜1 = 1⌝) : TwoProp))
    with ⟨%γ, #Hs⟩
  imod invP_alloc (D := nativeOnlyDec) (N := fun i => i % 2 = 0)
    (P := savedProp nativeOnlyDec Rank.zero γ (iprop(⌜1 = 1⌝) : TwoProp)) NSet.infinite_even
    (nspace_subset_below (by decide)) $$ [] with #Hinv
  · iexact Hs
  imod invP_acc (D := nativeOnlyDec) (nspace_subset_below (by decide))
    (nspace_subset_below (by decide)) $$ Hinv with ⟨Hs', Hclose⟩
  ihave %_ := savedProp_agree $$ [Hs']
  · isplitl []
    · iexact Hs
    · iexact Hs'
  imod Hclose $$ Hs'
  unfold invP invAt inv
  icases Hinv with ⟨%k, %hk, _⟩
  imodintro
  ipureintro
  exact ⟨k, hk⟩

/-! ## Three components: invariants, saved propositions and saved predicates -/

/-- The ghost state of a world with invariants, saved propositions and saved predicates over
`Nat`, with native labels only. -/
abbrev ThreeGF : Type → Type :=
  GProd (Over NativeOnly RegF)
    (GProd (GNamed (Over NativeOnly SavedF)) (GNamed (Over NativeOnly (SavedPredF Nat))))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev ThreeProp : Type := IProp Nat Unit ThreeGF

example : ∀ X, UCMRA (ThreeGF X) := inferInstance
example : InvIn ThreeGF NativeOnly := inferInstance
example : GhostIn (GNamed (Over NativeOnly SavedF)) ThreeGF := inferInstance
example : GhostIn (GNamed (Over NativeOnly (SavedPredF Nat))) ThreeGF := inferInstance

/-- Put a saved proposition and a saved predicate in one invariant of rank `1`, open and close
it, and read off through adequacy that its name has rank `1`. -/
example : ∃ k : IName Nat, k.1 = 1 := by
  refine fupd_soundness (S := below 2) (d := dec (GF := ThreeGF) nativeOnlyDec) (b := ()) trivial ?_
  iintro _
  imod savedProp_alloc_native (D := nativeOnlyDec) (P := (iprop(⌜1 = 1⌝) : ThreeProp))
    with ⟨%γ, #Hs⟩
  imod savedPred_alloc (D := nativeOnlyDec) (r := 0)
    (Φ := fun n : Nat => (iprop(⌜n < 5⌝) : ThreeProp))
    (fun _ => storable_of_fits (fits_pure 0 _)) with ⟨%δ, #Hp⟩
  imod invP_alloc (D := nativeOnlyDec) (N := fun _ => True)
    (P := iprop(savedProp nativeOnlyDec Rank.zero γ (iprop(⌜1 = 1⌝) : ThreeProp) ∗
      savedPred nativeOnlyDec 0 δ fun n : Nat => (iprop(⌜n < 5⌝) : ThreeProp)))
    NSet.infinite_univ (nspace_subset_below (by decide)) $$ [] with #Hinv
  · isplitl []
    · iexact Hs
    · iexact Hp
  imod invP_acc (D := nativeOnlyDec) (nspace_subset_below (by decide))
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
  unfold invP invAt inv
  icases Hinv with ⟨%k, %hk, _⟩
  imodintro
  ipureintro
  exact ⟨k, hk.1⟩

/-! ## Native labels beside a family of labels -/

/-- The labels and the components of the adapter are the sums, by definition. -/
example {I : Type u} [Rank I] (B : Type v) (GF U' : Type (max u v) → Type (max u v)) (r : I) :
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

/-- The interpretation of the labels of `BoolU`: `b` reads as `b = true`. -/
def boolD (r : Nat) (b : LabelAt Unit SumGF BoolU r) : SumProp := iprop(⌜b = true⌝)

instance boolD_stratified : Stratified boolD := ⟨fun _ _ => fits_pure _ _⟩

example : Stratified (WithNative.extend boolD) := inferInstance
example : ReadsNative (WithNative.extend boolD) := inferInstance

/-- The two readings of the extension. -/
example (r : Nat) (p : Carrier Unit SumGF r) : WithNative.extend boolD r (.inl p) = lift r p :=
  rfl

example (r : Nat) (b : Bool) : WithNative.extend boolD r (.inr b) = boolD r b := rfl

/-- A local bound on the labels of `BoolU` bounds the extension. -/
example (b : Nat) : DecBelow (dec (WithNative.extend boolD)) b :=
  DecBelow.extend_of_fits fun _ _ _ => fits_pure _ _

/-- A rank stores what fits at it and the meanings of the labels of `BoolU`. -/
example (r : Nat) (P : SumProp) :
    Storable (WithNative.extend boolD) r P ↔ Fits r P ∨ ∃ b, boolD r b = P :=
  storable_iff

/-- Allocate an invariant at a label of `BoolU` and one with a native body, open and close
both, and read off through adequacy that the name of the first has rank `0`. -/
example : ∃ k : IName Nat, k.1 = 0 := by
  refine fupd_soundness (S := below 1) (d := dec (WithNative.extend boolD)) (b := ()) trivial ?_
  iintro _
  imod invU_alloc (N := fun i => i % 2 = 0) (r := 0) true NSet.infinite_even
    (nspace_subset_below (by decide)) $$ [] with #Hu
  · unfold boolD; ipureintro; rfl
  imod invP_alloc (N := fun _ => True) (P := (iprop(⌜1 = 1⌝) : SumProp))
    NSet.infinite_univ (nspace_subset_below (by decide)) $$ [] with #Hp
  · ipureintro; rfl
  imod invU_acc true (nspace_subset_below (by decide))
    (nspace_subset_below (by decide)) $$ Hu with ⟨Hb, Hclose⟩
  imod Hclose $$ Hb
  imod invP_acc (nspace_subset_below (by decide)) (nspace_subset_below (by decide)) $$ Hp
    with ⟨H1, Hclose⟩
  imod Hclose $$ H1
  unfold invU invAt inv
  icases Hu with ⟨%k, %hk, _⟩
  imodintro
  ipureintro
  exact ⟨k, hk.1⟩

end Ghost.Worlds
end NoStepIndex

end
