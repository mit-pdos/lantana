module

public import NoStepIndex.Model.Formula.Theory
public import NoStepIndex.Model.Formula.Code

/-! # A third party's library: the claims that a formula is true

A library of claims written by a third party over the formula layer, once for every signature
pair, every level and every theory where it is installed (`Truth`), with nothing in the shared
reader changed (`docs/two-foundations.md` §5, "Adding a library of claims"). The claim that a
formula is true is valid at a knowledge where the formula reads (`truthValidity`), so a known one
gives the formula at what is known (`truth_elim`): up to its operation and position, it is
knowledge indexed by a formula. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.TruthLibrary
open Iris Iris.BI ORA

universe u v x

/-- The operation of the claim that a formula is true. -/
inductive TruthOp : Type x where
  /-- The child is true. -/
  | truth

/-- The fragment of the claims that a formula is true: one operation, with one child. -/
abbrev truth : Fragment.{x} := ⟨TruthOp, fun _ _ => PUnit⟩

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-- The validity of the claims that a formula is true: valid at a knowledge where the formula
reads. The injection is not used. -/
def truthValidity (L : Level S A B GF r) : Validity L truth where
  valid _ G a := L.eval G (a.kids ⟨⟩)

/-- The validity preserves fitting at `Rank.succ r`, with every injection: the reading does. -/
theorem truthValidity_preservesFits (L : Level S A B GF r) (ι : Local truth → Cl) :
    (truthValidity L).PreservesFits ι :=
  fun _ hG a => L.fits_eval hG (a.kids ⟨⟩)

/-- The claims that a formula is true are installed in the theory `T`. -/
class Truth {L : Level S A B GF r} (T : Theory L) [FragmentIn truth A] : Prop where
  /-- The validity is installed in the theory. -/
  installed : ValidityIn T (truthValidity L)

attribute [instance] Truth.installed

/-- The local claim that the code `p` is true: the claim keeps the formula, the code its
meaning. -/
abbrev truthClaim {L : Level S A B GF r} (p : Code L) : Local truth := ⟨.truth, fun _ => p.form⟩

/-- The code of the claim that the code `p` is true. -/
abbrev truthCode {L : Level S A B GF r} [FragmentIn truth A] (p : Code L) : Code L :=
  Code.ofClaim (truthClaim p)

variable {L : Level S A B GF r} (T : Theory L) [FragmentIn truth A] [Truth T]

/-- Introduction: the claim that `p` is true is known from `R` when `R` gives the meaning of `p`
at every generated knowledge. -/
theorem truth_intro {R : IProp I B GF} {p : Code L} (h : ∀ G, T.Generated G → R ⊢ p.pred G) :
    R ⊢ T.known (truthClaim p) :=
  T.known_inject_intro (truthValidity L) fun G hG => by
    change R ⊢ L.eval G p.form
    rw [p.read]
    exact h G hG

/-- Elimination: a known claim that `p` is true gives the meaning of `p` at what is known. -/
theorem truth_elim (p : Code L) : T.known (truthClaim p) ⊢ p.pred T.known := by
  rw [← p.read]
  exact T.known_inject_elim (truthValidity L) (truthClaim p)

end Formula.TruthLibrary
end NoStepIndex

end
