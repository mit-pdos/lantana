module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Model.Saved.Saved

/-! # Worlds with several libraries of ghost state

The world of the tower is built over any ghost state `GF`. A library does not choose it: it asks
for its own component (`GhostIn F GF`, or a class of its own that extends it, `InvIn GF U` for
invariants), and the world of a development is the product of the components of its libraries
(`GProd`), each found by instance search. This file builds such worlds and uses them.

* The world that has invariants and nothing else is the world over `Over U RegF`. It is a base
  and, at every rank, a cell of labels for every name, by `rfl`.
* A world with two components, invariants and saved propositions, with no names (`TwoGF`). Both
  components are found by instance search, on either side of a product.
* In it, a saved proposition of rank `0` is allocated and put in an invariant of rank `1`, the
  invariant is opened and closed, and adequacy (`fupd_soundness`) reads off the rank and the
  namespace of its name. Ghost state of rank `1` holds a saved proposition of rank `0`, as a
  proposition of lower rank, and gives it back exactly (`dec_native`).
* A world with three components: invariants, saved propositions and saved predicates
  (`ThreeGF`). The three are found by instance search, and one invariant holds a saved
  proposition and a saved predicate, read by the one decoder of the world. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Worlds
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
abbrev TwoGF : Type → Type := GProd (Over NoLabels RegF) (GNamed (Over NoLabels SavedF))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev TwoProp : Type := IProp Nat Unit TwoGF

example : ∀ X, UCMRA (TwoGF X) := inferInstance
example : InvIn TwoGF NoLabels := inferInstance
example : GhostIn (Over NoLabels RegF) TwoGF := inferInstance
example : GhostIn (GNamed (Over NoLabels SavedF)) TwoGF := inferInstance

/-- The components are found on either side of a product. -/
example (U : Type → Type) : InvIn (GProd (GNamed (Over U SavedF)) (Over U RegF)) U :=
  inferInstance

/-- A saved proposition of rank `0`. -/
example : ⊢ (|==> ∃ γ, savedProp noLabelDec 0 γ iprop(⌜1 = 1⌝) : TwoProp) :=
  savedProp_alloc (storable_of_fits (fits_pure 0 _))

/-- Agreement of saved propositions is equality, with no later. -/
example (γ : GName) (P Q : TwoProp) :
    savedProp noLabelDec 0 γ P ∗ savedProp noLabelDec 0 γ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- Ghost state of rank `1` holds a saved proposition of rank `0` as a proposition of lower
rank, and gives it back exactly. -/
example (γ : GName) (P : TwoProp) :
    dec noLabelDec ⟨1, .inl (repr 1 (savedProp noLabelDec 0 γ P))⟩ =
      savedProp noLabelDec 0 γ P :=
  dec_native (fits_savedProp Nat.zero_lt_one)

/-- A saved proposition of rank `1` that holds a saved proposition of rank `0`. -/
example (γ : GName) (P : TwoProp) :
    ⊢ (|==> ∃ γ', savedProp noLabelDec 1 γ' (savedProp noLabelDec 0 γ P) : TwoProp) :=
  savedProp_alloc (storable_of_fits (fits_savedProp Nat.zero_lt_one))

/-- The two components together: allocate a saved proposition of rank `0`, put it in an
invariant in the namespace of the even names (of rank `1`, found by instance search), open the
invariant, find the same saved proposition there, close it, and read off through adequacy that
the name of the invariant is an even name of rank `1`. -/
example : ∃ k : IName Nat, k.1 = 1 ∧ k.2 % 2 = 0 := by
  refine fupd_soundness (S := cut 2) (d := dec (GF := TwoGF) noLabelDec) (b := ()) trivial ?_
  iintro _
  imod savedProp_alloc_native (D := noLabelDec) (P := (iprop(⌜1 = 1⌝) : TwoProp))
    with ⟨%γ, #Hs⟩
  imod invP_alloc (D := noLabelDec) (N := fun i => i % 2 = 0)
    (P := savedProp noLabelDec Rank.zero γ (iprop(⌜1 = 1⌝) : TwoProp)) NSet.infinite_even
    (nspace_subset_cut (by decide)) $$ [] with #Hinv
  · iexact Hs
  imod invP_acc (D := noLabelDec) (nspace_subset_cut (by decide))
    (nspace_subset_cut (by decide)) $$ Hinv with ⟨Hs', Hclose⟩
  ihave %_ := savedProp_agree $$ [Hs']
  · isplitl []
    · iexact Hs
    · iexact Hs'
  imod Hclose $$ Hs'
  unfold invP inv
  icases Hinv with ⟨%k, %hk, _⟩
  imodintro
  ipureintro
  exact ⟨k, hk⟩

/-! ## Three components: invariants, saved propositions and saved predicates -/

/-- The ghost state of a world with invariants, saved propositions and saved predicates over
`Nat`, with no names. -/
abbrev ThreeGF : Type → Type :=
  GProd (Over NoLabels RegF)
    (GProd (GNamed (Over NoLabels SavedF)) (GNamed (Over NoLabels (SavedPredF Nat))))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev ThreeProp : Type := IProp Nat Unit ThreeGF

example : ∀ X, UCMRA (ThreeGF X) := inferInstance
example : InvIn ThreeGF NoLabels := inferInstance
example : GhostIn (GNamed (Over NoLabels SavedF)) ThreeGF := inferInstance
example : GhostIn (GNamed (Over NoLabels (SavedPredF Nat))) ThreeGF := inferInstance

/-- The three components together: allocate a saved proposition and a saved predicate of rank
`0`, put both in one invariant (of rank `1`, found by instance search), open it, find both
there, close it, and read off through adequacy that the name of the invariant has rank `1`. -/
example : ∃ k : IName Nat, k.1 = 1 := by
  refine fupd_soundness (S := cut 2) (d := dec (GF := ThreeGF) noLabelDec) (b := ()) trivial ?_
  iintro _
  imod savedProp_alloc_native (D := noLabelDec) (P := (iprop(⌜1 = 1⌝) : ThreeProp))
    with ⟨%γ, #Hs⟩
  imod savedPred_alloc (D := noLabelDec) (r := 0) (Φ := fun n : Nat => (iprop(⌜n < 5⌝) : ThreeProp))
    (fun _ => storable_of_fits (fits_pure 0 _)) with ⟨%δ, #Hp⟩
  imod invP_alloc (D := noLabelDec) (N := fun _ => True)
    (P := iprop(savedProp noLabelDec Rank.zero γ (iprop(⌜1 = 1⌝) : ThreeProp) ∗
      savedPred noLabelDec 0 δ fun n : Nat => (iprop(⌜n < 5⌝) : ThreeProp)))
    NSet.infinite_univ (nspace_subset_cut (by decide)) $$ [] with #Hinv
  · isplitl []
    · iexact Hs
    · iexact Hp
  imod invP_acc (D := noLabelDec) (nspace_subset_cut (by decide))
    (nspace_subset_cut (by decide)) $$ Hinv with ⟨⟨Hs', Hp'⟩, Hclose⟩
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
  unfold invP inv
  icases Hinv with ⟨%k, %hk, _⟩
  imodintro
  ipureintro
  exact ⟨k, hk.1⟩

end Worlds
end NoStepIndex

end

end
