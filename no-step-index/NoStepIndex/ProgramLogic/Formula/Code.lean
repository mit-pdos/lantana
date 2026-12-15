import NoStepIndex.ProgramLogic.Formula.Formula

/-! # Codes: a formula with its meaning

A *code* at a level `L` (`Encoded L`) is a formula together with its *meaning*, a proposition
`pred G` parametric in the knowledge `G`, and the proof that the formula reads as its meaning at
every knowledge (`ProgramLogic/Formula/Formula.lean`). The meaning is a field: the
constructors compute it, so one definition gives the formula and the meaning, and a meaning
stated on its own is compared with it by computation. The structure is named `Encoded`: the
codes of the types that a quantifier ranges over are the binder codes
(`ProgramLogic/Formula/Logic.lean`). The user of a code works with its meaning; the formula is
seen only by the library.

* A native leaf codes any proposition that fits at the rank `r` (`Encoded.native`).
* A call leaf codes the claim at the knowledge (`Encoded.call`): it reads as the claim
  (`Level.read_call`).
* A node codes an operation of a fragment whose algebra is installed at the level over codes
  (`Encoded.node`): its meaning is the algebra on the formulas and the meanings of the children,
  and its reading is the local reduction law (`Level.reduce`). The connectives
  (`ProgramLogic/Formula/Logic.lean`) and the handles of invariants
  (`ProgramLogic/Formula/Invariants.lean`) are nodes.
* A code may be given with its meaning stated (`Encoded.stated`): the same formula, with a
  meaning that is equal to the computed one, by `rfl` when it is. A library states the meaning
  of a code in the form its users destructure; the proof mode sees it.
* A claim whose postcondition is a family of codes (`Encoded.claim`) runs with the postcondition
  that the codes mean at what is known (`Encoded.execute`): a known claim gives its plain
  weakest precondition at what is known (`Level.run`), and the codes read their postconditions.
  It gives the claim about its expression at a larger mask whose codes follow from its own by
  their meanings at every global knowledge (`Encoded.known_consequence`, from
  `Claims.known_consequence`).

The meaning of each constructor is stated for `simp` (`Encoded.native_pred`,
`Encoded.call_pred`, `Encoded.node_pred`), by `rfl`; that of a stated code is the stated one by
reduction (`Encoded.stated_pred`).

**Replacement.** The meaning of a code is a predicate of the knowledge that unfolds by `rfl` to
what the constructors compute, so the rules of replacement (`Moves`,
`ProgramLogic/Knowledge/Replacement.lean`) apply to it as they are, the rule of each constructor
being that of the connective of its meaning:

| Constructor | Rule |
|---|---|
| `native`, `inv` | `Moves.const` |
| `call` | `Moves.claim` |
| `fact` | `Moves.pure` |
| `sep` / `wand` / `disj` | `Moves.sep` / `Moves.wand` / `Moves.or` |
| `box` | `Moves.intuitionistically` |
| `forall`, `exists`, `forallData`, `existsData` | `Moves.forall`, `Moves.exists` |
| `bigSep` | `Moves.bigSepL` |
| `stated` | the rules of the stated meaning |
| `node` of another fragment | the rules of the meaning its algebra gives |

A formula read at two knowledges, `L.eval G p.form` and `L.eval G' p.form`, is moved by rewriting
both readings to the meaning (`p.read G`, `p.read G'`) and moving the meaning. At a level, a
predicate that moves is withdrawn and deposited by `Level.withdraw` and `Level.deposit`
(`ProgramLogic/Formula/Formula.lean`).

| Statement | Here |
|---|---|
| a code: a formula, its meaning, and its reading | `Encoded` |
| a native leaf, a call leaf | `Encoded.native`, `Encoded.call` |
| a node of an installed fragment over codes | `Encoded.node` |
| a code with its meaning stated | `Encoded.stated` |
| their meanings, by computation | `Encoded.native_pred`, `Encoded.call_pred`, … |
| the claim of a family of codes, and its run | `Encoded.claim`, `Encoded.execute` |
| consequence at the claim of a family of codes | `Encoded.known_consequence` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

section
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

/-- **A native leaf**: any proposition that fits at the rank `r`, stored natively. -/
def native (R : IProp I B GF) (hR : Fits r R) : Encoded L where
  form := .native (repr r R)
  pred _ := R
  read _ := lift_repr hR

/-- The meaning of a native leaf. -/
@[simp] theorem native_pred (R : IProp I B GF) (hR : Fits r R)
    (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
    (native (L := L) R hR).pred G = R :=
  rfl

/-- **A call leaf**: the claim `c` at the knowledge. -/
def call (c : Cl) : Encoded L where
  form := .call c.mask c.expr c.post
  pred G := G c
  read G := L.read_call G c

/-- The meaning of a call leaf. -/
@[simp] theorem call_pred (c : Cl) (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
    (call (L := L) c).pred G = G c :=
  rfl

/-- **A node**: the operation `o` of a fragment whose algebra `a` is installed at the level, over
the codes `p`. Its meaning is the algebra on the formulas and the meanings of the children; it
reads as its meaning by the local reduction law (`Level.reduce`). -/
def node {F : Fragment.{max u v l}} [FragmentIn F S] (a : Algebra Mask Expr Val S B GF r F)
    [AlgebraIn L a] (o : F.Op) (p : F.Pos o (Carrier B GF r) → Encoded L) : Encoded L where
  form := Form.put o (fun j => (p j).form)
  pred G := a.run o (fun j => (p j).form) (fun j => (p j).pred G)
  read G := by
    rw [L.reduce a]
    exact congrArg (a.run o _) (funext fun j => (p j).read G)

/-- The meaning of a node. -/
@[simp] theorem node_pred {F : Fragment.{max u v l}} [FragmentIn F S]
    (a : Algebra Mask Expr Val S B GF r F) [AlgebraIn L a] (o : F.Op)
    (p : F.Pos o (Carrier B GF r) → Encoded L)
    (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
    (node a o p).pred G = a.run o (fun j => (p j).form) (fun j => (p j).pred G) :=
  rfl

/-- **A code with its meaning stated**: the formula of the code `p`, with the meaning `P`, equal
to that of `p` (by `rfl` when it is so by computation). It is reducible: at a reducible code
stated in this way, the meaning that instance search sees (in the proof mode, for one) is `P`. -/
abbrev stated (p : Encoded L) (P : PredK) (h : p.pred = P := by rfl) : Encoded L where
  form := p.form
  pred := P
  read G := h ▸ p.read G

/-- The meaning of a code with its meaning stated. It is not a `simp` lemma: `stated` is
reducible, so its left-hand side is the meaning itself, which `simp` would match everywhere. -/
theorem stated_pred (p : Encoded L) (P : PredK) (h : p.pred = P) :
    (p.stated P h).pred = P :=
  rfl

/-! ## The claim of a family of codes -/

variable [InvIn GF (Form Mask Expr Val S)] {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {J : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- The claim about the expression `e` at the mask `E` whose postcondition is the family of
codes `p`: the claim keeps the formulas, and the codes keep their meanings. -/
abbrev claim (E : Mask) (e : Expr) (p : Val → Encoded L) : Cl :=
  ⟨E, e, fun v => (p v).form⟩

/-- **The claim of a family of codes runs** with the postcondition that the codes mean at what is
known. -/
theorem execute (E : Mask) (e : Expr) (p : Val → Encoded L) :
    L.known J (claim E e p) ⊢ L.wp J E e (fun v => (p v).pred (L.known J)) := by
  have h : (fun v => L.eval (L.known J) ((claim E e p).post v)) =
      fun v => (p v).pred (L.known J) :=
    funext fun v => (p v).read (L.known J)
  rw [← h]
  exact L.run _

/-- **Consequence at the claim of a family of codes.** A known claim of the codes `p`, with a
resource `F`, gives the known claim of the codes `q` about the same expression at a larger mask,
if at every global knowledge `F` and the meanings of `p` give those of `q` after a masked update
at the mask of the claim of `p` (`Claims.known_consequence`): a code reads as its meaning. -/
theorem known_consequence {E E' : Mask} {e : Expr} {p q : Val → Encoded L} {F : IProp I B GF}
    (hE : NSet.Subset (L.mask E) (L.mask E'))
    (h : ∀ G, L.Global J G → ∀ v,
      F ∗ (p v).pred G ⊢ fupd L.domain (L.claims.dec G) (L.mask E) (L.mask E) ((q v).pred G)) :
    F ∗ L.known J (claim E e p) ⊢ L.known J (claim E' e q) :=
  Claims.known_consequence (A := L.claims) (S := L.domain) rfl hE fun G hG v => by
    show F ∗ L.eval G (p v).form ⊢
      fupd L.domain (L.claims.dec G) (L.mask E) (L.mask E) (L.eval G (q v).form)
    rw [(p v).read G, (q v).read G]
    exact h G hG v

end Encoded

end

end Formula
end NoStepIndex

end
