module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Ghost.Saved

/-! # Worlds with several libraries of ghost state

The world of the tower is built over any ghost state `GF` (`docs/two-foundations.md` §2). A
library does not choose it: it asks for its own component (`GhostIn F GF`, or `InvIn GF U` for
invariants), and the world of a development is the product of the components of its libraries
(`GProd`), each found by instance search. The file builds worlds of one, two and three
components, allocates and opens an invariant that holds saved propositions and predicates, and
reads the rank and the namespace of its name off adequacy (`fupd_soundness`). -/

@[expose] public noncomputable section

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

/-- That world has invariants, over the names `U`. -/
example (U : Type → Type) : InvIn (Over U RegF) U := inferInstance

/-! ## Two components: invariants and saved propositions -/

/-- The ghost state of a world with invariants and saved propositions, with no names. -/
abbrev TwoGF : Type → Type := GProd (Over NoNames RegF) (GNamed (Over NoNames SavedF))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev TwoProp : Type := IProp Nat Unit TwoGF

example : ∀ X, UCMRA (TwoGF X) := inferInstance
example : InvIn TwoGF NoNames := inferInstance
example : GhostIn (Over NoNames RegF) TwoGF := inferInstance
example : GhostIn (GNamed (Over NoNames SavedF)) TwoGF := inferInstance

/-- The components are found on either side of a product. -/
example (U : Type → Type) : InvIn (GProd (GNamed (Over U SavedF)) (Over U RegF)) U :=
  inferInstance

/-- A saved proposition of rank `0`. -/
example : ⊢ (|==> ∃ γ, savedProp noNamesDec 0 γ iprop(⌜1 = 1⌝) : TwoProp) :=
  savedProp_alloc (storable_of_fits (fits_pure 0 _))

/-- Agreement of saved propositions is equality, with no later. -/
example (γ : GName) (P Q : TwoProp) :
    savedProp noNamesDec 0 γ P ∗ savedProp noNamesDec 0 γ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- Ghost state of rank `1` holds a saved proposition of rank `0` and gives it back exactly. -/
example (γ : GName) (P : TwoProp) :
    dec noNamesDec ⟨1, .inl (repr 1 (savedProp noNamesDec 0 γ P))⟩ =
      savedProp noNamesDec 0 γ P :=
  dec_native (fits_savedProp Nat.zero_lt_one)

/-- A saved proposition of rank `1` that holds a saved proposition of rank `0`. -/
example (γ : GName) (P : TwoProp) :
    ⊢ (|==> ∃ γ', savedProp noNamesDec 1 γ' (savedProp noNamesDec 0 γ P) : TwoProp) :=
  savedProp_alloc (storable_of_fits (fits_savedProp Nat.zero_lt_one))

/-- Allocate a saved proposition of rank `0`, put it in an invariant of rank `1`, open and close
the invariant, and read off through adequacy that its name is an even name of rank `1`. -/
example : ∃ k : IName Nat, k.1 = 1 ∧ k.2 % 2 = 0 := by
  refine fupd_soundness (S := below 2) (d := dec (GF := TwoGF) noNamesDec) (b := ()) trivial ?_
  iintro _
  imod savedProp_alloc_native (D := noNamesDec) (P := (iprop(⌜1 = 1⌝) : TwoProp))
    with ⟨%γ, #Hs⟩
  imod invP_alloc (D := noNamesDec) (N := fun i => i % 2 = 0)
    (P := savedProp noNamesDec Rank.zero γ (iprop(⌜1 = 1⌝) : TwoProp)) NSet.infinite_even
    (nspace_subset_below (by decide)) $$ [] with #Hinv
  · iexact Hs
  imod invP_acc (D := noNamesDec) (nspace_subset_below (by decide))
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
`Nat`, with no names. -/
abbrev ThreeGF : Type → Type :=
  GProd (Over NoNames RegF)
    (GProd (GNamed (Over NoNames SavedF)) (GNamed (Over NoNames (SavedPredF Nat))))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev ThreeProp : Type := IProp Nat Unit ThreeGF

example : ∀ X, UCMRA (ThreeGF X) := inferInstance
example : InvIn ThreeGF NoNames := inferInstance
example : GhostIn (GNamed (Over NoNames SavedF)) ThreeGF := inferInstance
example : GhostIn (GNamed (Over NoNames (SavedPredF Nat))) ThreeGF := inferInstance

/-- Put a saved proposition and a saved predicate in one invariant of rank `1`, open and close
it, and read off through adequacy that its name has rank `1`. -/
example : ∃ k : IName Nat, k.1 = 1 := by
  refine fupd_soundness (S := below 2) (d := dec (GF := ThreeGF) noNamesDec) (b := ()) trivial ?_
  iintro _
  imod savedProp_alloc_native (D := noNamesDec) (P := (iprop(⌜1 = 1⌝) : ThreeProp))
    with ⟨%γ, #Hs⟩
  imod savedPred_alloc (D := noNamesDec) (r := 0) (Φ := fun n : Nat => (iprop(⌜n < 5⌝) : ThreeProp))
    (fun _ => storable_of_fits (fits_pure 0 _)) with ⟨%δ, #Hp⟩
  imod invP_alloc (D := noNamesDec) (N := fun _ => True)
    (P := iprop(savedProp noNamesDec Rank.zero γ (iprop(⌜1 = 1⌝) : ThreeProp) ∗
      savedPred noNamesDec 0 δ fun n : Nat => (iprop(⌜n < 5⌝) : ThreeProp)))
    NSet.infinite_univ (nspace_subset_below (by decide)) $$ [] with #Hinv
  · isplitl []
    · iexact Hs
    · iexact Hp
  imod invP_acc (D := noNamesDec) (nspace_subset_below (by decide))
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

end Ghost.Worlds
end NoStepIndex

end

end
