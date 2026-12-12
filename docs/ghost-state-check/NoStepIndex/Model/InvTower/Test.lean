import NoStepIndex.Model.InvTower.Registry
import NoStepIndex.Model.Saved.Saved

/-! # A world with two libraries of ghost state

Ranks `Nat`, the base `Unit`, no names, and the ghost state of invariants together with that of
saved propositions. The membership of each library in the world is found by instance search. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe u v

/-- The world at the constructor of the registry is a base and, at every rank, a cell of labels
for every name. -/
example (I : Type u) [Rank I] (B : Type v) (U : Type (max u v) → Type (max u v)) :
    World I B (Over U RegF) = (B × ((r : I) → Name → Cell (LabelAt B (Over U RegF) U r))) := rfl

/-- No names. -/
abbrev NoU : Type → Type := fun _ => Empty

/-- The ghost state of the test world: invariants and saved propositions. -/
abbrev TestGF : Type → Type := GProd (Over NoU RegF) (GNamed (Over NoU SavedF))

example : ∀ X, UCMRA (TestGF X) := inferInstance
example : GhostIn (Over NoU RegF) TestGF := inferInstance
example : GhostIn (GNamed (Over NoU SavedF)) TestGF := inferInstance

example : InvIn TestGF NoU := inferInstance
example (U : Type → Type) : InvIn (Over U RegF) U := inferInstance
example (U : Type → Type) : InvIn (GProd (GNamed (Over U SavedF)) (Over U RegF)) U := inferInstance

/-- The propositions of the test world. -/
abbrev TestProp := IProp Nat Unit TestGF

/-- The interpretation of no names. -/
def noD (r : Nat) (u : NoU (Carrier Unit TestGF r)) : TestProp := nomatch u

instance : Stratified noD := ⟨fun _ u => nomatch u⟩

/-- A saved proposition of rank `0`. -/
example : ⊢ (|==> ∃ γ, savedProp noD 0 γ iprop(⌜1 = 1⌝) : TestProp) :=
  savedProp_alloc (storable_of_fits (fits_pure 0 _))

/-- Agreement of saved propositions is equality, with no later. -/
example (γ : GName) (P Q : TestProp) : savedProp noD 0 γ P ∗ savedProp noD 0 γ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- Ghost state of rank `1` stores a proposition about the ghost state of rank `0`, and gives it
back exactly. -/
example (γ : GName) (P : TestProp) :
    dec noD ⟨1, .inl (repr 1 (savedProp noD 0 γ P))⟩ = savedProp noD 0 γ P :=
  dec_native (fits_savedProp Nat.zero_lt_one)

/-- A saved proposition of rank `1` that holds a saved proposition of rank `0`. -/
example (γ : GName) (P : TestProp) :
    ⊢ (|==> ∃ γ', savedProp noD 1 γ' (savedProp noD 0 γ P) : TestProp) :=
  savedProp_alloc (storable_of_fits (fits_savedProp Nat.zero_lt_one))

/-- Every finite list of names is bounded in its local names. -/
private theorem exists_bound (l : List (IName Nat)) : ∃ m : Nat, ∀ k ∈ l, k.2 < m := by
  induction l with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons k l ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max (k.2 + 1) m, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hm k' hk') (Nat.le_max_right _ _)

/-- Allocate an invariant at rank `0` in the namespace of the even names, open and close it, and
conclude through adequacy that the namespace is inhabited. -/
example : ∃ k : IName Nat, k.1 = 0 ∧ k.2 % 2 = 0 := by
  let S : NSet (IName Nat) := cut 1
  let N : NSet (IName Nat) := fun k => k.1 = 0 ∧ k.2 % 2 = 0
  let d : Label Nat Unit TestGF NoU → TestProp := fun _ => iprop(True)
  let c : Label Nat Unit TestGF NoU := ⟨0, .inl (ofPred fun _ => True)⟩
  have hfresh : ∀ l : List (IName Nat), ∃ k, k ∉ l ∧ S k ∧ N k ∧
      Registry.admits (PROP := TestProp) k c := by
    intro l
    obtain ⟨m, hm⟩ := exists_bound l
    refine ⟨(0, 2 * m), fun hk => ?_, Nat.zero_lt_one, ⟨rfl, Nat.mul_mod_right 2 m⟩, rfl⟩
    have : 2 * m < m := hm _ hk
    omega
  have hNS : NSet.Subset N S := fun k hk => show k.1 < 1 from hk.1 ▸ Nat.zero_lt_one
  refine fupd_soundness (S := S) (d := d) (b := ()) trivial ?_
  iintro _
  imod inv_alloc (S := S) (d := d) (E := S) (N := N) (c := c) hfresh $$ [] with #Hinv
  · ipureintro; trivial
  imod inv_acc (d := d) hNS hNS $$ Hinv with ⟨Hd, Hclose⟩
  imod Hclose $$ Hd
  unfold inv
  icases Hinv with ⟨%k, %hk, _⟩
  imodintro
  ipureintro
  exact ⟨k, hk⟩

end NoStepIndex

end
