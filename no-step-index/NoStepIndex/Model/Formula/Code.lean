module

public import NoStepIndex.Model.Formula.Syntax

/-! # Codes: a formula with its meaning

A code (`Code L`) is a formula with its meaning, a predicate of the knowledge, and the proof that
the formula reads as its meaning. The constructors compute the meaning and are reducible, so that a
library writes one definition for both and the proof mode sees the meaning in the form its users
take apart. Each meaning unfolds to connectives, so that `Moves` applies to it as it is. Codes are
the form in which a library states its rules. See `docs/two-foundations.md` §5. -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

/-- A code: a formula, its meaning, and the proof that the formula reads as the meaning. -/
structure Code (L : Level S A B GF r) where
  /-- The formula. -/
  form : L.Fm
  /-- The meaning, parametric in the knowledge. -/
  pred : L.PredK
  /-- The formula reads as the meaning at every knowledge. -/
  read : ∀ G, L.eval G form = pred G

namespace Code
variable {L : Level S A B GF r}

/-! ## Leaves and nodes -/

/-- The code of the formula `x`, whose meaning is its reading: every formula is a code. -/
abbrev ofForm (x : L.Fm) : Code L where
  form := x
  pred G := L.eval G x
  read _ := rfl

/-- A native leaf: any proposition that fits at the rank `r`. -/
abbrev native (P : IProp I B GF) (hP : Fits r P) : Code L where
  form := .native (repr r P)
  pred _ := P
  read _ := lift_repr hP

/-- The ask of the claim `c`: its meaning is the knowledge at `c`. -/
abbrev ofClaim (c : L.Claim) : Code L where
  form := Form.ofClaim c
  pred G := G c
  read G := L.eval_ofClaim G c

/-- The ask of a local claim, the operation `o` over the formulas of the codes `p`: its meaning is
the knowledge at the injected claim, not the meanings of the children. -/
abbrev ask {F : Fragment.{max u v}} [h : FragmentIn F A] (o : F.Op)
    (p : F.Pos o (Carrier B GF r) → Code L) : Code L :=
  ofClaim (Claim.inject ⟨o, fun j => (p j).form⟩)

/-- A node of a fragment whose algebra `alg` is installed at the level, over the codes `p`. -/
abbrev node {F : Fragment.{max u v}} [FragmentIn F S] (alg : Algebra S A B GF r F)
    [AlgebraIn L alg] (o : F.Op) (p : F.Pos o (Carrier B GF r) → Code L) : Code L where
  form := Form.put o (fun j => (p j).form)
  pred G := alg.eval o (fun j => (p j).form) (fun j => (p j).pred G)
  read G := by
    rw [L.reduce alg]
    exact congrArg (alg.eval o _) (funext fun j => (p j).read G)

/-- The code `p` with its meaning stated as `P`, by `rfl` when it is so by computation, so that
the meaning that instance search and the proof mode see is `P`. -/
abbrev stated (p : Code L) (P : L.PredK) (h : p.pred = P := by rfl) : Code L where
  form := p.form
  pred := P
  read G := h ▸ p.read G

end Code

end Formula
end NoStepIndex

end
