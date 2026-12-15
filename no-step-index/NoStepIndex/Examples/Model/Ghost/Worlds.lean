import NoStepIndex.Model.InvTower.Invariants
import NoStepIndex.Model.Ghost.Saved
import NoStepIndex.ProgramLogic.Formula.Syntax

/-! # Worlds with several libraries of ghost state

The world of the tower is built over any ghost state `GF` (`docs/two-foundations.md` §2). A
library does not choose it: it asks for its own component (`GhostIn F GF`, or `InvIn GF U` for
invariants), and the world of a development is the product of the components of its libraries
(`GProd`), each found by instance search. The file builds worlds of one, two and three
components, allocates and opens an invariant that holds saved propositions and predicates, and
reads the rank and the namespace of its name off adequacy (`fupd_soundness`). The last two
sections take the labels of a family beside the native labels (`WithNative`), and the formulas
as the labels (`Formula.Form`, with no claim and no language). -/

noncomputable section

namespace NoStepIndex
namespace Ghost.Worlds
open Iris Iris.BI Iris.ProofMode ORA Pred

universe u v l

/-! ## The world of invariants -/

/-- The world over the ghost state of invariants alone is a base and, at every rank, a cell of
labels for every name. -/
example (I : Type u) [Rank I] (B : Type v) (U : Type (max u v) → Type (max u v)) :
    World I B (Over U RegF) = (B × ((r : I) → Name → Cell (LabelAt B (Over U RegF) U r))) := rfl

/-- That world has invariants, over the labels `U`. -/
example (U : Type → Type) : InvIn (Over U RegF) U := inferInstance

/-! ## Two components: invariants and saved propositions -/

/-- The ghost state of a world with invariants and saved propositions, with native labels only. -/
abbrev TwoGF : Type → Type := GProd (Over NoNames RegF) (GNamed (Over NoNames SavedF))

/-- The propositions of that world: ranks `Nat` and the base `Unit`. -/
abbrev TwoProp : Type := IProp Nat Unit TwoGF

example : ∀ X, UCMRA (TwoGF X) := inferInstance
example : InvIn TwoGF NoNames := inferInstance
example : NativeLabel NoNames := inferInstance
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
    dec noNamesDec ⟨1, repr 1 (savedProp noNamesDec 0 γ P)⟩ = savedProp noNamesDec 0 γ P :=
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
`Nat`, with native labels only. -/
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
  imod invU_alloc (D' := boolD) (N := fun i => i % 2 = 0) (r := 0) true NSet.infinite_even
    (nspace_subset_below (by decide)) $$ [] with #Hu
  · unfold boolD; ipureintro; rfl
  imod invP_alloc (N := fun _ => True) (P := (iprop(⌜1 = 1⌝) : SumProp))
    NSet.infinite_univ (nspace_subset_below (by decide)) $$ [] with #Hp
  · ipureintro; rfl
  imod invU_acc (D' := boolD) true (nspace_subset_below (by decide))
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

/-! ## Formulas as labels -/

section Formulas
open Formula
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)} [∀ X, UCMRA (GF X)]

/-- The labels of a formula world are the formulas, and its components store formulas, by
definition. -/
example (r : I) : LabelAt B GF (Form Mask Expr Val S) r = Form Mask Expr Val S (Carrier B GF r) :=
  rfl

example (X : Type (max u v l)) :
    Over (Form Mask Expr Val S) RegF X = RegF (Form Mask Expr Val S X) := rfl

example (X : Type (max u v l)) :
    Over (Form Mask Expr Val S) SavedF X = SavedF (Form Mask Expr Val S X) := rfl

/-- The label of `invP N P` is the native leaf of the representative of `P`. -/
example [InvIn GF (Form Mask Expr Val S)] (N : Name → Prop) (P : IProp I B GF) {r : I}
    [HasRank P r] :
    invP N P = invAt N r (Form.native (repr r P) : Form Mask Expr Val S (Carrier B GF r)) :=
  rfl

end Formulas

/-- A signature with no slot, at the universe `1`. -/
abbrev bigSig : Formula.Signature.{1} := ⟨Empty, fun e => nomatch e⟩

/-- The native label of the formulas is found when the universes of the masks, the expressions
and the carrier differ, as in a world over the ordinals. -/
example : NativeLabel (Formula.Form (ULift.{1} Nat) Nat Nat bigSig) := inferInstance

/-- A signature with no slot. -/
abbrev smallSig : Formula.Signature.{0} := ⟨Empty, fun e => nomatch e⟩

/-- The formulas over it at the ranks `Nat`. -/
abbrev FormU : Type → Type := Formula.Form Unit Nat Nat smallSig

/-- The ghost state of a world with invariants and saved propositions over formulas. -/
abbrev FormGF : Type → Type := GProd (Over FormU RegF) (GNamed (Over FormU SavedF))

example : InvIn FormGF FormU := inferInstance
example : NativeLabel FormU := inferInstance

/-- The invariant with a native body in that world: the registry and the native label are found
by instance search. -/
example (N : Name → Prop) (P : IProp Nat Unit FormGF) [HasRank P 0] :
    invP N P = invAt N 0 (Formula.Form.native (repr 0 P) : LabelAt Unit FormGF FormU 0) :=
  rfl

end Ghost.Worlds
end NoStepIndex

end
