import NoStepIndex.ProgramLogic.Formula.Code

/-! # Invariants of formulas, and the fragment of their handles

The signature of the world of a level is the formulas
(`NoStepIndex/ProgramLogic/Formula/Formula.lean`), whatever their fragments: a formula `p` of the
rank `r` is a name of the rank `r`, and its invariant in a namespace `N` is `invU N r p`
(`NoStepIndex/Model/InvTower/Invariants.lean`). The decoder of a level `L` reads that name as the
reading of `p` at the knowledge (`Level.interp_self`). So at every level of the rank `r`, the
invariant of a formula is opened and allocated at every knowledge, with the reading of the
formula as its body (`Level.inv_acc`, `Level.inv_alloc`, `Level.inv_alloc_self`). The rules hold
over the domain of the level, at any mask; opening asks that the names of the namespace be in the
mask, allocation that the namespace be infinite.

On codes (`NoStepIndex/ProgramLogic/Formula/Code.lean`): the handle of the invariant of a code
(`Encoded.handle`) is opened and allocated at a global knowledge `G` with the meaning of the code
at `G` as its body (`Encoded.inv_acc`, `Encoded.inv_alloc`, `Encoded.inv_alloc_self`): the user
of a code never sees its formula.

**The fragment of the handles.** The rules above hold at every level, with the handle a
proposition next to the formulas. The fragment `handles` puts the handles into the syntax: an
operation is a namespace `N`, with one child. Its algebra `handlesAlgebra` reads the node as the
handle of the invariant of the formula of the child in `N`, which fits at `Rank.succ r`; it observes
the formula of the child and ignores its meaning, so the meaning of the node does not depend on
the knowledge. Where the fragment and its algebra are installed (`Handles L`), the handle of a
code has a code (`Encoded.inv`), so a contract may hold the invariants of formulas; its reading is
the handle at every knowledge, global or not (`Encoded.eval_inv`).

**The ground level.** `Level.ground H` is the level of the rank `r` made from the algebras `H`
of a signature: a mask is a set of names below `Rank.succ r` (`MaskAt r`), read as itself, and
the names of the other ranks mean `False`. The level above a level
(`Level.above`, `NoStepIndex/ProgramLogic/Formula/Import.lean`) is made from algebras at a
higher rank in the same way.

| Statement | Here |
|---|---|
| open the invariant of a formula, at every level and every knowledge | `Level.inv_acc` |
| allocate it (from a body that may use its handle) | `Level.inv_alloc`, `Level.inv_alloc_self` |
| the handle of the invariant of a code | `Encoded.handle` |
| open it, at a global knowledge | `Encoded.inv_acc` |
| allocate it | `Encoded.inv_alloc`, `Encoded.inv_alloc_self` |
| the fragment of the handles, its algebra | `handles`, `handlesAlgebra` |
| the handles are installed at a level | `Handles` |
| the code of the handle of a code | `Encoded.inv`, `Encoded.inv_pred` |
| its reading is the handle at every knowledge | `Encoded.eval_inv` |
| the masks below `Rank.succ r`, the full mask | `MaskAt`, `MaskAt.full` |
| the level made from the algebras of a signature at the rank `r` | `Level.ground` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l x

section
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)]
  {r : I}

set_option hygiene false in
/-- The formulas of the rank `r`. -/
local notation "Fm" => Form Mask Expr Val S (Carrier B GF r)

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF

variable {N : Name → Prop} {E : NSet (IName I)}

/-! ## The invariant of a formula -/

section Formula
variable (L : Level Mask Expr Val S B GF r)

/-- **Open the invariant of a formula**, at every level `L` of its rank and every knowledge `G`:
the body is the reading of the formula at `G` (`Level.interp_self`). The names of the namespace
are in the mask. -/
theorem Level.inv_acc (p : Fm) (G : Know) (hE : NSet.Subset (nspace r N) E) :
    invU N r p ⊢ fupd L.domain (L.claims.dec G) E (NSet.diff E (nspace r N))
      iprop(L.eval G p ∗
        (L.eval G p -∗ fupd L.domain (L.claims.dec G) (NSet.diff E (nspace r N)) E emp)) :=
  L.interp_self G p ▸ invU_acc (D := L.interp G) p (nspace_subset_cut (Rank.lt_succ r)) hE

/-- **Allocate the invariant of a formula**, at every level `L` of its rank and every knowledge
`G`, from the reading of the formula at `G`, in an infinite namespace. -/
theorem Level.inv_alloc (p : Fm) (G : Know) (hN : NSet.Infinite N) :
    L.eval G p ⊢ fupd L.domain (L.claims.dec G) E E (invU N r p) :=
  L.interp_self G p ▸ invU_alloc (D := L.interp G) p hN (nspace_subset_cut (Rank.lt_succ r))

/-- **Allocate the invariant of a formula from a body that uses its handle**, at every level `L`
of its rank and every knowledge `G`, in an infinite namespace. -/
theorem Level.inv_alloc_self (p : Fm) (G : Know) (hN : NSet.Infinite N) :
    (invU N r p -∗ L.eval G p) ⊢ fupd L.domain (L.claims.dec G) E E (invU N r p) :=
  L.interp_self G p ▸
    invU_alloc_self (D := L.interp G) p hN (nspace_subset_cut (Rank.lt_succ r))

end Formula

/-! ## The invariant of a code -/

namespace Encoded
variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {L : Level Mask Expr Val S B GF r} (p : Encoded L)

/-- The handle of the invariant of the code `p` in the namespace `N`. -/
abbrev handle (N : Name → Prop) : IProp I B GF := invU N r p.form

/-- **Open the invariant of a code** at a global knowledge `G`: the body is the meaning of the
code at `G`. -/
theorem inv_acc {G : Know} (h : L.Global G) (hE : NSet.Subset (nspace r N) E) :
    p.handle N ⊢ fupd L.domain (L.claims.dec G) E (NSet.diff E (nspace r N))
      iprop(p.pred G ∗
        (p.pred G -∗ fupd L.domain (L.claims.dec G) (NSet.diff E (nspace r N)) E emp)) :=
  p.read G h ▸ L.inv_acc p.form G hE

/-- **Allocate the invariant of a code** at a global knowledge `G`, from its meaning at `G`. -/
theorem inv_alloc {G : Know} (h : L.Global G) (hN : NSet.Infinite N) :
    p.pred G ⊢ fupd L.domain (L.claims.dec G) E E (p.handle N) :=
  p.read G h ▸ L.inv_alloc p.form G hN

/-- **Allocate the invariant of a code from a body that uses its handle**, at a global knowledge
`G`. -/
theorem inv_alloc_self {G : Know} (h : L.Global G) (hN : NSet.Infinite N) :
    (p.handle N -∗ p.pred G) ⊢ fupd L.domain (L.claims.dec G) E E (p.handle N) :=
  p.read G h ▸ L.inv_alloc_self p.form G hN

end Encoded

end

/-! ## The fragment of the handles -/

/-- **The fragment of the handles**: an operation is a namespace, with one child. -/
abbrev handles : Fragment.{x} := ⟨ULift.{x} (Name → Prop), fun _ _ => PUnit⟩

section Handles
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)] {r : I}

/-- **The algebra of the handles** at the rank `r`: the node of the namespace `N` is the handle
of the invariant of the formula of its child in `N`. It observes the formula of the child and
ignores its meaning. -/
def handlesAlgebra : Algebra Mask Expr Val S B GF r handles.{max u v l} where
  run N kids _ := invU N.down r (kids ⟨⟩)
  fits _ _ _ _ := HasRank.fits

/-- **The handles are installed at the level `L`**: the fragment `handles` is in the signature,
and `handlesAlgebra` is its algebra at `L`. -/
class Handles (L : Level Mask Expr Val S B GF r) extends FragmentIn handles.{max u v l} S where
  /-- The algebra of the handles is installed at the level. -/
  installed : AlgebraIn L (handlesAlgebra (Mask := Mask) (Expr := Expr) (Val := Val) (B := B)
    (GF := GF) (r := r) (S := S))

attribute [instance] Handles.installed

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {L : Level Mask Expr Val S B GF r} [Handles L]

/-- **The code of the handle** of the invariant of the code `p` in the namespace `N`: the node of
`N` over `p`. Its meaning is the handle, at every knowledge. -/
def Encoded.inv (p : Encoded L) (N : Name → Prop) : Encoded L :=
  Encoded.node handlesAlgebra ⟨N⟩ fun _ => p

/-- The meaning of the code of a handle. -/
@[simp] theorem Encoded.inv_pred (p : Encoded L) (N : Name → Prop)
    (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
    (p.inv N).pred G = p.handle N :=
  rfl

/-- **The reading of the code of a handle is the handle, at every knowledge**, global or not: the
local reduction law (`Level.reduce`), whose algebra observes the formula of the child and not its
reading. -/
theorem Encoded.eval_inv (p : Encoded L) (N : Name → Prop)
    (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
    L.eval G (p.inv N).form = p.handle N :=
  L.reduce handlesAlgebra G ⟨N⟩ fun _ => p.form

end Handles

/-! ## The ground level -/

section Ground
variable {I : Type u} [Rank I]

/-- The masks of the level of the rank `r`: the sets of names below `Rank.succ r`. -/
abbrev MaskAt (r : I) : Type u := {E : NSet (IName I) // NSet.Subset E (cut (Rank.succ r))}

/-- The full mask of the rank `r`: every name below `Rank.succ r`. -/
abbrev MaskAt.full (r : I) : MaskAt r := ⟨cut (Rank.succ r), NSet.Subset.refl _⟩

variable {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)} [∀ X, UCMRA (GF X)]
  {r : I}

/-- **The ground level of the rank `r`**, made from the algebras `H` of the signature: a mask is
a set of names below `Rank.succ r`, read as itself; the names of the other ranks mean `False`. -/
abbrev Level.ground (H : (i : S.Slot) → Algebra (MaskAt r) Expr Val S B GF r (S.part i)) :
    Level (MaskAt r) Expr Val S B GF r where
  algebra := H
  mask E := E.val
  mask_subset E := E.property
  rest _ _ := iprop(False)
  fits_rest _ _ := fits_false _

end Ground

end Formula
end NoStepIndex

end
