module

public import NoStepIndex.Model.Formula.Syntax

/-! # Codes: a formula with its meaning

A code at a level `L` (`Code L`) is a formula with its meaning, a predicate of the knowledge,
and the proof that the formula reads as its meaning at every knowledge (`Code.read`). The
constructors compute the meaning, so a library writes one definition for both, and they are
reducible, so the proof mode and instance search see the meaning of a code in the form its users
take apart. Every formula is a code whose meaning is its reading (`Code.ofForm`), so a rule over
codes covers every formula; a native leaf is a code whose meaning is its proposition
(`Code.native`); an ask is a code whose meaning is the knowledge at its claim (`Code.ofClaim`,
`Code.ask`); a node is read by its algebra (`Code.node`). A meaning stated as another definition
is compared with the computed one by `rfl` (`Code.stated`). Each meaning unfolds to connectives,
so the rules of replacement (`Moves`, `Model/Knowledge/Polarity.lean`) apply to it as they are.
The theory of `Model/Formula/Theory.lean` does not use codes; they are the form in which a library
states its rules. See `docs/two-foundations.md` §5. -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-- A code at the level `L`: a formula, its meaning, and the proof that the formula reads as the
meaning at every knowledge. -/
structure Code (L : Level S A B GF r) where
  /-- The formula. -/
  form : Fm
  /-- The meaning, parametric in the knowledge. -/
  pred : PredK
  /-- The formula reads as the meaning at every knowledge. -/
  read : ∀ G, L.eval G form = pred G

namespace Code
variable {L : Level S A B GF r}

/-! ## Leaves and nodes -/

/-- The code of the formula `x`, whose meaning is its reading: every formula is a code. -/
abbrev ofForm (x : Fm) : Code L where
  form := x
  pred G := L.eval G x
  read _ := rfl

/-- A native leaf: any proposition that fits at the rank `r`. -/
abbrev native (P : IProp I B GF) (hP : Fits r P) : Code L where
  form := .native (repr r P)
  pred _ := P
  read _ := lift_repr hP

/-- The ask of the claim `c`: its meaning is the knowledge at `c`. -/
abbrev ofClaim (c : Cl) : Code L where
  form := Form.ofClaim c
  pred G := G c
  read G := L.eval_ofClaim G c

/-- The ask of a local claim of a fragment in `A`: the operation `o` over the formulas of the
codes `p`. Its meaning is the knowledge at the injected claim; the meanings of the children are
not read. -/
abbrev ask {F : Fragment.{max u v}} [h : FragmentIn F A] (o : F.Op)
    (p : F.Pos o (Carrier B GF r) → Code L) : Code L :=
  ofClaim (Claim.inject ⟨o, fun j => (p j).form⟩)

/-- A node: the operation `o` of a fragment whose algebra `alg` is installed at the level, over the
codes `p`; it reads as its meaning by the local reduction law (`Level.reduce`). -/
abbrev node {F : Fragment.{max u v}} [FragmentIn F S] (alg : Algebra S A B GF r F)
    [AlgebraIn L alg] (o : F.Op) (p : F.Pos o (Carrier B GF r) → Code L) : Code L where
  form := Form.put o (fun j => (p j).form)
  pred G := alg.eval o (fun j => (p j).form) (fun j => (p j).pred G)
  read G := by
    rw [L.reduce alg]
    exact congrArg (alg.eval o _) (funext fun j => (p j).read G)

/-- The code `p` with its meaning stated as `P`, by `rfl` when it is so by computation, so that
the meaning that instance search and the proof mode see is `P`. -/
abbrev stated (p : Code L) (P : PredK) (h : p.pred = P := by rfl) : Code L where
  form := p.form
  pred := P
  read G := h ▸ p.read G

end Code

end Formula
end NoStepIndex

end
