import NoStepIndex.Tests.Model.Knowledge.Strata
import NoStepIndex.Model.Formula.Theory
import NoStepIndex.Model.Formula.Code
import NoStepIndex.Tests.Interface.Extended

/-!
Lean checks of the review, part 5: the tests (chapter 6, §6.3). Not part of the package. Run from
`no-step-index/`: `lake env lean ../docs/publication-review-2/checks/Check5.lean` (expected: no
output).

* **C16** (E13). The headline theorem of `Tests/Model/Knowledge/Strata.lean`,
  `upper_zero : Known true n → n = 0`, is vacuous: nothing is known at the upper stratum
  (`upper_empty`), so the same proof term proves `n = 17` (`upper_anything`). A repair is
  proved: with the upper validity `lower n ∨ (n = 1 ∧ ¬ G 2)` the upper stratum knows exactly the
  claim `0` (`upper_iff`), and the claim `1` is valid at what is known and is not known
  (`one_valid_not_known`).
* **C17** (E15). A model-level test of the coinduction rule that the author of a library of claims
  is given, `Theory.known_inject_cofix_map`, which nothing in the package uses: a library whose
  claim `n` is valid when the claim `n + 1` is known. Every claim of the chain is known, and no
  finite unfolding proves it.
* **C18** is `c18-stored-update.sh` (the demonstration of the combination compiles with its
  fitting section removed).
* **C19** (E17). Two refusals of the tactics that no test pins, as they print today: `wp_pures` at
  a goal that is no weakest precondition names a tactic the user did not call (`wp_finish`) and a
  goal the user did not write (`P -∗ P` for `P ⊢ P`); `wp_cofix` at a total weakest precondition
  says that the goal does not end in a weakest precondition.
* **C20** (E18). `Tests/Interface/Extended.lean`: the closing at the rank above `ω`, which the
  docstring of the file and the guide say it contains, is one line and is not there; and the code
  that the file writes with raw constructors and a universe is the notation's (`rfl`). The
  instance that `Tests/Interface/Var.lean` declares as a workaround is not needed.
-/

namespace C16
open NoStepIndex NoStepIndex.Lattice NoStepIndex.Tests.Model.Knowledge.Strata

/-- Nothing is known at the upper stratum: `⊤` is generated, and the upper validity at `⊤` is
false everywhere. -/
theorem upper_empty (n : Nat) : ¬ Known true n := by
  intro h
  rw [upper_eq] at h
  have := set_le_iff.mp (Generated.known_le_apply (V := valid true fun s _ => Known s)
    (generated_top)) n h
  exact this.2 (set_le_iff.mp (le_top (x := fun _ => True)) (n + 1) trivial)

/-- So the theorem of the test holds with any statement in the place of `n = 0`. -/
theorem upper_anything {n : Nat} (h : Known true n) : n = 17 := (upper_empty n h).elim

/-! A repair: an upper validity that is negative in itself and is not false at `⊤`. The claim `1`
is valid when the claim `2` is not known. -/

def valid' : (r : Bool) → (∀ s, Below s r → Nat → Prop) → (Nat → Prop) → Nat → Prop
  | false, _, _ => fun n => n = 0
  | true, lower, G => fun n => lower false ⟨rfl, rfl⟩ n ∨ (n = 1 ∧ ¬G 2)

abbrev Known' : (r : Bool) → Nat → Prop :=
  knownStrat below_wf (fun r lower => Generated (valid' r lower)) valid'

theorem upper_eq' : Known' true = known (valid' true fun s _ => Known' s) :=
  (knownStrat_eq true).trans knownAmong_generated

theorem lower_iff (n : Nat) : Known' false n ↔ n = 0 := by
  refine ⟨fun h => set_le_iff.mp (knownStrat_generated_consistent false) n h, fun h => ?_⟩
  have e : Known' false = known (valid' false fun s _ => Known' s) :=
    (knownStrat_eq false).trans knownAmong_generated
  rw [e]
  exact set_le_iff.mp (le_known (z := fun n => n = 0) fun _ _ => set_le_iff.mpr fun _ h => h) n h

/-- The upper stratum knows exactly the claim `0`. -/
theorem upper_iff (n : Nat) : Known' true n ↔ n = 0 := by
  rw [upper_eq']
  constructor
  · intro h
    have := set_le_iff.mp (Generated.known_le_apply
      (V := valid' true fun s _ => Known' s) generated_top) n h
    rcases this with h0 | ⟨_, h2⟩
    · exact (lower_iff n).1 h0
    · exact (h2 (set_le_iff.mp (le_top (x := fun _ => True)) 2 trivial)).elim
  · intro h
    refine set_le_iff.mp
      (le_known (z := fun n => n = 0) fun _ _ => set_le_iff.mpr fun m hm => ?_) n h
    exact Or.inl ((lower_iff m).2 hm)

/-- The claim `1` is valid at what is known and is not known: the knowledge is consistent and is
not a fixed point of its validity. -/
theorem one_valid_not_known :
    valid' true (fun s _ => Known' s) (Known' true) 1 ∧ ¬ Known' true 1 :=
  ⟨Or.inr ⟨rfl, fun h => absurd ((upper_iff 2).1 h) (by decide)⟩,
   fun h => absurd ((upper_iff 1).1 h) (by decide)⟩

end C16

namespace C17
open NoStepIndex NoStepIndex.Formula
open Iris Iris.BI ORA

universe u v x

structure ChainOp : Type x where
  index : Nat

abbrev chain : Fragment.{x} := ⟨ChainOp, fun _ _ => PEmpty⟩

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

abbrev chainClaim {L : Level S A B GF r} (n : Nat) : L.Local chain := ⟨⟨n⟩, nofun⟩

/-- The claim `n` is valid when the claim `n + 1` is known: it names the claims of its own
library. -/
def chainValidity (L : Level S A B GF r) : Validity L chain where
  valid ι G a := G (ι (chainClaim (a.op.index + 1)))

theorem chain_known {L : Level S A B GF r} (T : Theory L) [FragmentIn chain A]
    [ValidityIn T (chainValidity L)] (n : Nat) :
    (emp : IProp I B GF) ⊢ T.known (Claim.inject (chainClaim (L := L) n)) :=
  T.known_inject_cofix_map (chainValidity L) chainClaim (P := fun _ => emp)
    (fun _ _ hP n => hP (n + 1)) n

end C17

namespace C19
open NoStepIndex
open Iris BI Iris.ProofMode
open Iris.ProgramLogic
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}

/-- error: wp_finish: the goal iprop(P -∗ P) is not a weakest precondition of HeapLang -/
#guard_msgs in
example (P : iProp B GF) : P ⊢ P := by wp_pures

/--
error: wp_cofix: twp β d E hl((#1 + #1))
  Φ is not a telescope of universal quantifiers and wands that ends in a weakest precondition whose hypotheses are those of every configuration
-/
#guard_msgs in
example (Φ : Val → iProp B GF) : ⊢ twp β d E hl(#1 + #1) Φ := by wp_cofix as IH

end C19

namespace C20
open NoStepIndex NoStepIndex.Tests.Interface.Extended
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig
open Ordinals Ordinals.Ordinal
open Tests.Interface.Var
open Tests.Model.Formula.Sums (facts factsValidity)

/-- The closing at the rank above `ω`. -/
theorem varClient_omega_adequate (σ : State) :
    Adequate varClient σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (S := omegaSig) varClient_omega_wp σ

variable {S : Sig} [FragmentIn facts S.asks] [ValidityIn S.theory (factsValidity S.level)]

/-- The code of the cell in the notation of codes. -/
noncomputable abbrev evenCell' (l : Loc) : S.Code :=
  code(∃ n : Int, l ↦ hl_val(#n) ∗ □ known(factClaim (n % 2 = 0)))

example (l : Loc) : evenCell' (S := S) l = evenCell l := rfl

/-! `Tests/Interface/Var.lean` ll. 29–30 declares the algebra of the user's ghost constructor "in
one step, so that instance search does not take `VarF X` apart". With that instance switched off,
the signatures with the variables, the search for their ghost component and both closings
elaborate. (`Var.lean` itself also compiles with the two lines deleted.) -/

noncomputable section
open Examples.RecursiveMailbox
attribute [-instance] NoStepIndex.Tests.Interface.Var.VarF.instUCMRA

abbrev mailSig' : Sig :=
  heapSig (ExtRes := GenMap MonoNat) (ExtGF := GNamed VarF) (extNodes := .single mailboxes)

abbrev omegaSig' : Sig := heapSig (ExtGF := GNamed VarF) (rank := Rank.succ ω)

example : GhostIn (GNamed VarF) mailSig'.GF := inferInstance
example : GhostIn (GNamed VarF) omegaSig'.GF := inferInstance

example (σ : State) : Adequate varClient σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (S := mailSig') varClient_wp σ

example (σ : State) : Adequate varClient σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (S := omegaSig') (varClient_wpAt ω) σ
end

end C20
