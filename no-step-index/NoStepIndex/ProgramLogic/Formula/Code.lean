module

public import NoStepIndex.ProgramLogic.Formula.Formula

/-! # Codes: a formula with its meaning

A code at a level `L` (`Encoded L`) is a formula with its meaning, a predicate of the knowledge, and
the proof that the formula reads as its meaning at every knowledge (`Encoded.read`). The
constructors compute the meaning, so a library writes one definition for both, and a meaning stated
in the form its users destructure is compared with the computed one by `rfl` (`Encoded.stated`).
Each meaning unfolds to connectives, so the rules of replacement (`Moves`,
`ProgramLogic/Knowledge/Replacement.lean`) apply to it as they are. A claim whose postcondition is a
family of codes runs with their meanings at what is known (`Encoded.execute`). The structure is
named `Encoded` because the codes of the types that a quantifier ranges over are the binder codes
(`ProgramLogic/Formula/Binders.lean`). See `docs/two-foundations.md` §5.

## Main statements

`Encoded.execute`, `Encoded.known_consequence` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-- A code at the level `L`: a formula, its meaning, and the proof that the formula reads as the
meaning at every knowledge. -/
structure Encoded (L : Level Mask Expr Val S B GF r) where
  /-- The formula. -/
  form : Fm
  /-- The meaning, parametric in the knowledge. -/
  pred : PredK
  /-- The formula reads as the meaning at every knowledge. -/
  read : ∀ G, L.eval G form = pred G

namespace Encoded
variable {L : Level Mask Expr Val S B GF r}

/-! ## Leaves and nodes -/

/-- A native leaf: any proposition that fits at the rank `r`. -/
def native (R : IProp I B GF) (hR : Fits r R) : Encoded L where
  form := .native (repr r R)
  pred _ := R
  read _ := lift_repr hR

@[simp] theorem native_pred (R : IProp I B GF) (hR : Fits r R)
    (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
    (native (L := L) R hR).pred G = R :=
  rfl

/-- The formula of a native code is the native label of the representative. -/
theorem native_form (R : IProp I B GF) (hR : Fits r R) :
    (native (L := L) R hR).form = NativeLabel.encode (U := Form Mask Expr Val S) (repr r R) :=
  rfl

/-- A call leaf: the claim `c` at the knowledge. -/
def call (c : Cl) : Encoded L where
  form := .call c.mask c.expr c.post
  pred G := G c
  read G := L.read_call G c

@[simp] theorem call_pred (c : Cl) (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
    (call (L := L) c).pred G = G c :=
  rfl

/-- A node: the operation `o` of a fragment whose algebra `a` is installed at the level, over the
codes `p`; it reads as its meaning by the local reduction law (`Level.reduce`). -/
def node {F : Fragment.{max u v l}} [FragmentIn F S] (a : Algebra Mask Expr Val S B GF r F)
    [AlgebraIn L a] (o : F.Op) (p : F.Pos o (Carrier B GF r) → Encoded L) : Encoded L where
  form := Form.put o (fun j => (p j).form)
  pred G := a.run o (fun j => (p j).form) (fun j => (p j).pred G)
  read G := by
    rw [L.reduce a]
    exact congrArg (a.run o _) (funext fun j => (p j).read G)

@[simp] theorem node_pred {F : Fragment.{max u v l}} [FragmentIn F S]
    (a : Algebra Mask Expr Val S B GF r F) [AlgebraIn L a] (o : F.Op)
    (p : F.Pos o (Carrier B GF r) → Encoded L)
    (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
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
theorem stated_pred (p : Encoded L) (P : PredK) (h : p.pred = P) :
    (p.stated P h).pred = P :=
  rfl

/-! ## The claim of a family of codes -/

variable [InvIn GF (Form Mask Expr Val S)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {J : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- The claim about `e` at the mask `E` whose postcondition is the family of codes `p`: the claim
keeps the formulas, the codes their meanings. -/
abbrev claim (E : Mask) (e : Expr) (p : Val → Encoded L) : Cl :=
  ⟨E, e, fun v => (p v).form⟩

/-- The claim of a family of codes runs with the postcondition that the codes mean at what is known.
-/
theorem execute (E : Mask) (e : Expr) (p : Val → Encoded L) :
    L.known J (claim E e p) ⊢ L.wp J E e (fun v => (p v).pred (L.known J)) :=
  L.run_of_eq fun v => (p v).read (L.known J)

/-- Consequence at the claim of a family of codes: a known claim of `p` and a resource `F` give the
known claim of `q` at a larger mask, if at every global knowledge `F` and the meanings of `p` give
those of `q` after a masked update. -/
theorem known_consequence {E E' : Mask} {e : Expr} {p q : Val → Encoded L} {F : IProp I B GF}
    (hE : NSet.Subset (L.mask E) (L.mask E'))
    (h : ∀ G, L.Global J G → ∀ v,
      F ∗ (p v).pred G ⊢ fupd L.domain (L.claims.dec G) (L.mask E) (L.mask E) ((q v).pred G)) :
    F ∗ L.known J (claim E e p) ⊢ L.known J (claim E' e q) :=
  Claims.known_consequence (A := L.claims) (S := L.domain) rfl hE fun G hG v => by
    change F ∗ L.eval G (p v).form ⊢
      fupd L.domain (L.claims.dec G) (L.mask E) (L.mask E) (L.eval G (q v).form)
    rw [(p v).read G, (q v).read G]
    exact h G hG v

end Encoded

end Formula
end NoStepIndex

end
