import NoStepIndex.Model.Formula.Syntax

/-! # Codes: a formula with its meaning

A code at a level `L` (`Encoded L`) is a formula with its meaning, a predicate of the knowledge,
and the proof that the formula reads as its meaning at every knowledge (`Encoded.read`). The
constructors compute the meaning, so a library writes one definition for both, and a meaning
stated in the form its users destructure is compared with the computed one by `rfl`
(`Encoded.stated`). An ask is a code whose meaning is the knowledge at its claim (`Encoded.askKey`,
`Encoded.ask`); a node is read by its algebra (`Encoded.node`). Each meaning unfolds to
connectives, so the rules of replacement (`Moves`, `Model/Logic/Polarity.lean`) apply to it as
they are. The structure is named `Encoded` because the codes of the types that a quantifier
ranges over are the binder codes (`Model/Formula/Binders.lean`). See `docs/two-foundations.md`
§5. -/

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-- A code at the level `L`: a formula, its meaning, and the proof that the formula reads as the
meaning at every knowledge. -/
structure Encoded (L : Level S A B GF r) where
  /-- The formula. -/
  form : Fm
  /-- The meaning, parametric in the knowledge. -/
  pred : PredK
  /-- The formula reads as the meaning at every knowledge. -/
  read : ∀ G, L.eval G form = pred G

namespace Encoded
variable {L : Level S A B GF r}

/-! ## Leaves and nodes -/

/-- A native leaf: any proposition that fits at the rank `r`. -/
def native (R : IProp I B GF) (hR : Fits r R) : Encoded L where
  form := .native (repr r R)
  pred _ := R
  read _ := lift_repr hR

@[simp] theorem native_pred (R : IProp I B GF) (hR : Fits r R) (G : Know) :
    (native (L := L) R hR).pred G = R :=
  rfl

/-- The ask of the key `k`: its meaning is the knowledge at `k`. -/
def askKey (k : Key) : Encoded L where
  form := Form.ofClaim k
  pred G := G k
  read G := L.eval_ofClaim G k

@[simp] theorem askKey_pred (k : Key) (G : Know) : (askKey (L := L) k).pred G = G k :=
  rfl

/-- The ask of a local claim of a fragment in `A`: the operation `o` over the formulas of the
codes `p`. Its meaning is the knowledge at the injected claim; the meanings of the children are
not read. -/
def ask {F : Fragment.{max u v}} [h : FragmentIn F A] (o : F.Op)
    (p : F.Pos o (Carrier B GF r) → Encoded L) : Encoded L where
  form := Form.putAsk o (fun j => (p j).form)
  pred G := G (Claim.inject ⟨o, fun j => (p j).form⟩)
  read G := L.eval_putAsk G o _

@[simp] theorem ask_pred {F : Fragment.{max u v}} [h : FragmentIn F A] (o : F.Op)
    (p : F.Pos o (Carrier B GF r) → Encoded L) (G : Know) :
    (ask o p).pred G = G (Claim.inject ⟨o, fun j => (p j).form⟩) :=
  rfl

/-- A node: the operation `o` of a fragment whose algebra `a` is installed at the level, over the
codes `p`; it reads as its meaning by the local reduction law (`Level.reduce`). -/
def node {F : Fragment.{max u v}} [FragmentIn F S] (a : Algebra S A B GF r F) [AlgebraIn L a]
    (o : F.Op) (p : F.Pos o (Carrier B GF r) → Encoded L) : Encoded L where
  form := Form.put o (fun j => (p j).form)
  pred G := a.run o (fun j => (p j).form) (fun j => (p j).pred G)
  read G := by
    rw [L.reduce a]
    exact congrArg (a.run o _) (funext fun j => (p j).read G)

@[simp] theorem node_pred {F : Fragment.{max u v}} [FragmentIn F S] (a : Algebra S A B GF r F)
    [AlgebraIn L a] (o : F.Op) (p : F.Pos o (Carrier B GF r) → Encoded L) (G : Know) :
    (node a o p).pred G = a.run o (fun j => (p j).form) (fun j => (p j).pred G) :=
  rfl

/-- The code `p` with its meaning stated as `P`, by `rfl` when it is so by computation. Reducible,
so the meaning that instance search and the proof mode see is `P`. -/
abbrev stated (p : Encoded L) (P : PredK) (h : p.pred = P := by rfl) : Encoded L where
  form := p.form
  pred := P
  read G := h ▸ p.read G

/-- Not a `simp` lemma: `stated` is reducible, so its left-hand side is the meaning itself, which
`simp` would match everywhere. -/
theorem stated_pred (p : Encoded L) (P : PredK) (h : p.pred = P) : (p.stated P h).pred = P :=
  rfl

end Encoded

end Formula
end NoStepIndex
