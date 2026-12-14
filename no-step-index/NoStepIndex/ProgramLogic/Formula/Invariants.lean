import NoStepIndex.ProgramLogic.Formula.Code

/-! # Invariants of formulas, and their handles as ghost leaves

The signature of the world of a level is the formulas
(`NoStepIndex/ProgramLogic/Formula/Formula.lean`), whatever its ghost leaves mean: a formula `p`
of the rank `r` is a name of the rank `r`, and its invariant in a namespace `N` is `invU N r p`
(`NoStepIndex/Model/InvTower/Invariants.lean`). The decoder of a level `L` reads that name as the
reading of `p` at the knowledge (`Level.interp_self`). So at every level of the rank `r`, the
invariant of a formula is opened and allocated at every knowledge, with the reading of the
formula as its body (`Level.inv_acc`, `Level.inv_alloc`, `Level.inv_alloc_self`). The rules hold
over the domain of the level, at any mask; opening asks that the names of the namespace be in the
mask, allocation that the namespace be infinite.

On codes (`NoStepIndex/ProgramLogic/Formula/Code.lean`): the handle of the invariant of a code
(`Encoded.handle`) is opened and allocated at a global knowledge `G` with `P G` itself as its
body (`Encoded.inv_acc`, `Encoded.inv_alloc`, `Encoded.inv_alloc_self`): the user of a code never
sees its formula.

**The level of the invariants.** The rules above hold at every level, with the handle a
proposition next to the formulas. The level `Level.inv r` is the choice of ghost leaves that puts
the handles themselves into the syntax: a ghost leaf is a namespace `N`, and the leaf `ghost N p`
reads as the handle of the invariant of the formula `p` in `N`, which fits at `Rank.succ r`; a
mask is a set of names below `Rank.succ r` (`MaskAt r`), read as itself; the names of the other
ranks mean `False`. At this level the handle of a code has a code (`Encoded.inv`), so a contract
may hold the invariants of formulas. The level of the invariants above a level
(`Level.invAbove`, `NoStepIndex/ProgramLogic/Formula/Import.lean`) is the same choice at a higher
rank.

| Statement | Here |
|---|---|
| open the invariant of a formula, at every level and every knowledge | `Level.inv_acc` |
| allocate it (from a body that may use its handle) | `Level.inv_alloc`, `Level.inv_alloc_self` |
| the handle of the invariant of a code | `Encoded.handle` |
| open it, at a global knowledge | `Encoded.inv_acc` |
| allocate it | `Encoded.inv_alloc`, `Encoded.inv_alloc_self` |
| the masks below `Rank.succ r`, the full mask | `MaskAt`, `MaskAt.full` |
| the level of the invariants of the rank `r` | `Level.inv` |
| the code of the handle of a code, at that level | `Encoded.inv` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l a

section
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {A : Type a} {Code : Type l}
  {El : Type (max u v l a) → Code → Type (max u v l a)}
  {B : Type (max v l a)} [UCMRA B] {GF : Type (max u v l a) → Type (max u v l a)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val A Code El)]
  {r : I}

set_option hygiene false in
/-- The formulas of the rank `r`. -/
local notation "Fm" => Form Mask Expr Val A Code El (Carrier B GF r)

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF

variable {N : Name → Prop} {E : NSet (IName I)}

/-! ## The invariant of a formula -/

section Formula
variable (L : Level Mask Expr Val A Code El B GF r)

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
  {L : Level Mask Expr Val A Code El B GF r} {P : Know → IProp I B GF} (p : Encoded L P)

/-- The handle of the invariant of the code `p` in the namespace `N`. -/
abbrev handle (N : Name → Prop) : IProp I B GF := invU N r p.form

/-- **Open the invariant of a code** at a global knowledge `G`: the body is `P G`. -/
theorem inv_acc {G : Know} (h : L.Global G) (hE : NSet.Subset (nspace r N) E) :
    p.handle N ⊢ fupd L.domain (L.claims.dec G) E (NSet.diff E (nspace r N))
      iprop(P G ∗ (P G -∗ fupd L.domain (L.claims.dec G) (NSet.diff E (nspace r N)) E emp)) :=
  p.read G h ▸ L.inv_acc p.form G hE

/-- **Allocate the invariant of a code** at a global knowledge `G`, from `P G`. -/
theorem inv_alloc {G : Know} (h : L.Global G) (hN : NSet.Infinite N) :
    P G ⊢ fupd L.domain (L.claims.dec G) E E (p.handle N) :=
  p.read G h ▸ L.inv_alloc p.form G hN

/-- **Allocate the invariant of a code from a body that uses its handle**, at a global knowledge
`G`. -/
theorem inv_alloc_self {G : Know} (h : L.Global G) (hN : NSet.Infinite N) :
    (p.handle N -∗ P G) ⊢ fupd L.domain (L.claims.dec G) E E (p.handle N) :=
  p.read G h ▸ L.inv_alloc_self p.form G hN

end Encoded

end

/-! ## The level of the invariants -/

section
variable {I : Type u} [Rank I]

/-- The masks of the level of the rank `r`: the sets of names below `Rank.succ r`. -/
abbrev MaskAt (r : I) : Type u := {E : NSet (IName I) // NSet.Subset E (cut (Rank.succ r))}

/-- The full mask of the rank `r`: every name below `Rank.succ r`. -/
abbrev MaskAt.full (r : I) : MaskAt r := ⟨cut (Rank.succ r), NSet.Subset.refl _⟩

variable {Expr Val Code : Type l} {El : Type (max u v l) → Code → Type (max u v l)}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)} [∀ X, UCMRA (GF X)]

/-- **The level of the invariants of the rank `r`.** A ghost leaf is a namespace `N`, and the
leaf about the formula `p` is the handle of the invariant of `p` in `N`; a mask is a set of names
below `Rank.succ r`, read as itself; the names of the other ranks mean `False`. -/
abbrev Level.inv (r : I) [InvIn GF (Form (MaskAt r) Expr Val (Name → Prop) Code El)] :
    Level (MaskAt r) Expr Val (Name → Prop) Code El B GF r where
  ghost N p := invU N r p
  fits_ghost _ _ := HasRank.fits
  mask E := E.val
  mask_subset E := E.property
  rest _ _ := iprop(False)
  fits_rest _ _ := fits_false _

variable {r : I} [InvIn GF (Form (MaskAt r) Expr Val (Name → Prop) Code El)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]

set_option hygiene false in
/-- The level. -/
local notation "LI" => Level.inv (Expr := Expr) (Val := Val) (Code := Code) (El := El) (B := B)
  (GF := GF) r

/-- **The code of the handle** of the invariant of the code `p` in the namespace `N`, at the
level of the invariants: the ghost leaf `N` about `p`. -/
def Encoded.inv
    {P : (Claim (MaskAt r) Expr Val (Name → Prop) Code El (Carrier B GF r) → IProp I B GF) →
      IProp I B GF}
    (p : Encoded (LI) P) (N : Name → Prop) : Encoded (LI) (fun _ => p.handle N) :=
  Encoded.ghost N p

end

end Formula
end NoStepIndex

end
