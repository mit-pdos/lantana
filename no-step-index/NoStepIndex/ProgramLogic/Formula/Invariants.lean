module

public import NoStepIndex.ProgramLogic.Formula.Code

/-! # Invariants of formulas, and the fragment of their handles

A formula `p` of the rank `r` is a label of the rank `r`, and its invariant in a namespace `N` is
`invAt N r p` (`Model/InvTower/Invariants.lean`). The decoder of a level reads that label as the
reading of `p` at the knowledge, so at every level of the rank `r` the invariant of a formula, and
the handle of a code (`Encoded.handle`), are opened and allocated at every knowledge with the
reading, or the meaning, as body. A native leaf is the native label of the family, so the handle
of a native code is `invP` at the same rank (`Encoded.native_handle`). The fragment `handles` puts
the handles into the syntax: its algebra observes the formula of the child and ignores its
meaning, so the code of a handle (`Encoded.inv`) does not depend on the knowledge and moves along
every polarity. The ground level (`Level.ground`) is made from the algebras of a signature, with
the sets of names below `Rank.succ r` as masks. See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l x

section Invariant
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)]
  {r : I}

open Formula.Notation

variable {N : Name → Prop} {E : NSet (IName I)}

/-! ## The invariant of a formula -/

section Formula
variable (L : Level Mask Expr Val S B GF r)

/-- Open the invariant of a formula at every level of its rank and every knowledge `G`: the body is
the reading of the formula at `G`. -/
theorem Level.inv_acc (p : Fm) (G : Know) (hE : NSet.Subset (nspace r N) E) :
    invAt N r p ⊢ fupd L.domain (L.claims.dec G) E (NSet.diff E (nspace r N))
      iprop(L.eval G p ∗
        (L.eval G p -∗ fupd L.domain (L.claims.dec G) (NSet.diff E (nspace r N)) E emp)) := by
  have h := invAt_acc (D := L.interp G) p (nspace_subset_below (Rank.lt_succ r)) hE
  rwa [dec_mk, L.interp_self] at h

theorem Level.inv_alloc_self (p : Fm) (G : Know) (hN : NSet.Infinite N) :
    (invAt N r p -∗ L.eval G p) ⊢ fupd L.domain (L.claims.dec G) E E (invAt N r p) := by
  have h := invAt_alloc (D := L.interp G) (E := E) p hN (nspace_subset_below (Rank.lt_succ r))
  rwa [dec_mk, L.interp_self] at h

theorem Level.inv_alloc (p : Fm) (G : Know) (hN : NSet.Infinite N) :
    L.eval G p ⊢ fupd L.domain (L.claims.dec G) E E (invAt N r p) :=
  (wand_intro sep_elim_left).trans (L.inv_alloc_self p G hN)

end Formula

/-! ## The invariant of a code -/

namespace Encoded
variable {L : Level Mask Expr Val S B GF r} (p : Encoded L)

/-- The handle of the invariant of the code `p` in the namespace `N`. -/
abbrev handle (N : Name → Prop) : IProp I B GF := invAt N r p.form

/-- Open the invariant of a code at every knowledge `G`: the body is the meaning of the code at `G`.
-/
theorem inv_acc (G : Know) (hE : NSet.Subset (nspace r N) E) :
    p.handle N ⊢ fupd L.domain (L.claims.dec G) E (NSet.diff E (nspace r N))
      iprop(p.pred G ∗
        (p.pred G -∗ fupd L.domain (L.claims.dec G) (NSet.diff E (nspace r N)) E emp)) :=
  p.read G ▸ L.inv_acc p.form G hE

theorem inv_alloc (G : Know) (hN : NSet.Infinite N) :
    p.pred G ⊢ fupd L.domain (L.claims.dec G) E E (p.handle N) :=
  p.read G ▸ L.inv_alloc p.form G hN

theorem inv_alloc_self (G : Know) (hN : NSet.Infinite N) :
    (p.handle N -∗ p.pred G) ⊢ fupd L.domain (L.claims.dec G) E E (p.handle N) :=
  p.read G ▸ L.inv_alloc_self p.form G hN

/-- The handle of the native code of `P` is the invariant with body `P`, at the same rank. -/
theorem native_handle (P : IProp I B GF) [HasRank P r] :
    (native (L := L) P HasRank.fits).handle N = invP N P (r := r) :=
  rfl

end Encoded

/-! ## The fragment of the handles -/

/-- The fragment of the handles: an operation is a namespace, with one child. -/
abbrev handles : Fragment.{x} := ⟨ULift.{x} (Name → Prop), fun _ _ => PUnit⟩

section Handles

/-- The algebra of the handles at the rank `r`: the node of `N` is the handle of the invariant of
the formula of its child in `N`; the meaning of the child is ignored. -/
def handlesAlgebra : Algebra Mask Expr Val S B GF r handles.{max u v l} where
  run N kids _ := invAt N.down r (kids ⟨⟩)
  fits _ _ _ _ := HasRank.fits

/-- The handles are installed at the level `L`: `handles` is in the signature, with
`handlesAlgebra`. -/
class Handles (L : Level Mask Expr Val S B GF r) extends FragmentIn handles.{max u v l} S where
  /-- The algebra of the handles is installed at the level. -/
  installed : AlgebraIn L (handlesAlgebra (Mask := Mask) (Expr := Expr) (Val := Val) (B := B)
    (GF := GF) (r := r) (S := S))

attribute [instance] Handles.installed

variable {L : Level Mask Expr Val S B GF r} [Handles L]

/-- The code of the handle of the invariant of `p` in `N`, whose meaning is the handle at every
knowledge. -/
def Encoded.inv (p : Encoded L) (N : Name → Prop) : Encoded L :=
  Encoded.node handlesAlgebra ⟨N⟩ fun _ => p

@[simp] theorem Encoded.inv_pred (p : Encoded L) (N : Name → Prop)
    (G : Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) :
    (p.inv N).pred G = p.handle N :=
  rfl

end Handles

end Invariant

/-! ## The ground level -/

section Ground
variable {I : Type u} [Rank I]

/-- The masks of the level of the rank `r`: the sets of names below `Rank.succ r`. -/
abbrev MaskAt (r : I) : Type u := {E : NSet (IName I) // NSet.Subset E (below (Rank.succ r))}

/-- The full mask of the rank `r`: every name below `Rank.succ r`. -/
abbrev MaskAt.full (r : I) : MaskAt r := ⟨below (Rank.succ r), NSet.Subset.refl _⟩

variable {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)} [∀ X, UCMRA (GF X)]
  {r : I}

/-- The ground level of the rank `r` from the algebras `H`: a mask is a set of names below
`Rank.succ r`, read as itself; the formulas of the other ranks are read by `defaultRest`. -/
abbrev Level.ground (H : (i : S.Slot) → Algebra (MaskAt r) Expr Val S B GF r (S.part i)) :
    Level (MaskAt r) Expr Val S B GF r where
  algebra := H
  mask E := E.val
  mask_subset E := E.property
  rest := defaultRest
  fits_rest := fits_defaultRest
  rest_native _ _ := rfl

end Ground

end Formula
end NoStepIndex

end

end
