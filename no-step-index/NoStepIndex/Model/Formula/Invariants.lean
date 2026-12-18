module

public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.Model.InvTower.Invariants

/-! # Invariants of formulas, and the fragment of their handles

Every namespace of the rank of a level is in its domain (`Level.nspace_subset_domain`). A formula
`x` of the rank `r` is a label of the rank `r`, and its invariant in a namespace `N` is
`invAt N r x` (`Model/InvTower/Invariants.lean`). The decoder of a level reads that label as the
reading of `x` at the knowledge, so at every level of the rank `r` the invariant of a formula
(`Level.inv_acc`, `Level.inv_alloc`), and the handle of a code (`Code.handle`), are opened and
allocated at every knowledge with the reading, or the meaning, as body. A native leaf is the
native label of the family, so the handle of a native code is `invP` at the same rank
(`Code.native_handle`). The fragment `handles` puts the handles into the syntax (`handlesAlgebra`,
`Handles`): its algebra observes the formula of the child and ignores its meaning, so the code of
a handle (`Code.inv`) does not depend on the knowledge and moves along every polarity. For
clients: no theorem of the core rests on it. See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v x

section Invariant
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}

open Formula.Notation

variable {N : Name → Prop} {E : NSet (IName I)}

/-! ## The invariant of a formula -/

section Level
variable (L : Level S A B GF r)

omit [InvIn GF (Form S A)] in
/-- Every namespace of the rank of a level is in its domain. -/
theorem Level.nspace_subset_domain (N : Name → Prop) : NSet.Subset (nspace r N) L.domain :=
  nspace_subset_below (Rank.lt_succ r)

/-- Open the invariant of a formula at every level of its rank and every knowledge `G`: the body is
the reading of the formula at `G`. -/
theorem Level.inv_acc (x : Fm) (G : Know) (hE : NSet.Subset (nspace r N) E) :
    invAt N r x ⊢ fupd L.domain (L.dec G) E (NSet.diff E (nspace r N))
      iprop(L.eval G x ∗
        (L.eval G x -∗ fupd L.domain (L.dec G) (NSet.diff E (nspace r N)) E emp)) :=
  L.interp_self G x ▸ invAt_acc x (L.nspace_subset_domain N) hE

theorem Level.inv_alloc_self (x : Fm) (G : Know) (hN : PredInfinite N) :
    (invAt N r x -∗ L.eval G x) ⊢ fupd L.domain (L.dec G) E E (invAt N r x) :=
  L.interp_self G x ▸ invAt_alloc_self x hN (L.nspace_subset_domain N)

theorem Level.inv_alloc (x : Fm) (G : Know) (hN : PredInfinite N) :
    L.eval G x ⊢ fupd L.domain (L.dec G) E E (invAt N r x) :=
  L.interp_self G x ▸ invAt_alloc x hN (L.nspace_subset_domain N)

end Level

/-! ## The invariant of a code -/

namespace Code
variable {L : Level S A B GF r} (p : Code L)

/-- The handle of the invariant of the code `p` in the namespace `N`. -/
abbrev handle (N : Name → Prop) : IProp I B GF := invAt N r p.form

/-- Open the invariant of a code at every knowledge `G`: the body is the meaning of the code at `G`.
-/
theorem handle_acc (G : Know) (hE : NSet.Subset (nspace r N) E) :
    p.handle N ⊢ fupd L.domain (L.dec G) E (NSet.diff E (nspace r N))
      iprop(p.pred G ∗
        (p.pred G -∗ fupd L.domain (L.dec G) (NSet.diff E (nspace r N)) E emp)) :=
  p.read G ▸ L.inv_acc p.form G hE

theorem handle_alloc (G : Know) (hN : PredInfinite N) :
    p.pred G ⊢ fupd L.domain (L.dec G) E E (p.handle N) :=
  p.read G ▸ L.inv_alloc p.form G hN

theorem handle_alloc_self (G : Know) (hN : PredInfinite N) :
    (p.handle N -∗ p.pred G) ⊢ fupd L.domain (L.dec G) E E (p.handle N) :=
  p.read G ▸ L.inv_alloc_self p.form G hN

/-- The handle of the native code of `P` is the invariant with body `P`, at the same rank. -/
theorem native_handle (P : IProp I B GF) [HasRank P r] :
    (native (L := L) P HasRank.fits).handle N = invP N P (r := r) :=
  rfl

end Code

/-! ## The fragment of the handles -/

/-- The fragment of the handles: an operation is a namespace, with one child. -/
abbrev handles : Fragment.{x} := ⟨ULift.{x} (Name → Prop), fun _ _ => PUnit⟩

section Handles

/-- The algebra of the handles at the rank `r`: the node of `N` is the handle of the invariant of
the formula of its child in `N`; the meaning of the child is ignored. -/
def handlesAlgebra : Algebra S A B GF r handles.{max u v} where
  eval N kids _ := invAt N.down r (kids ⟨⟩)
  fits _ _ _ _ := HasRank.fits

/-- The handles, a fragment of the node signature, are installed at the level `L`: the algebra at
their slot is `handlesAlgebra`. -/
class Handles (L : Level S A B GF r) [FragmentIn handles.{max u v} S] : Prop where
  /-- The algebra of the handles is installed at the level. -/
  installed : AlgebraIn L handlesAlgebra

attribute [instance] Handles.installed

variable {L : Level S A B GF r} [FragmentIn handles.{max u v} S] [Handles L]

/-- The code of the handle of the invariant of `p` in `N`, whose meaning is the handle at every
knowledge. -/
abbrev Code.inv (p : Code L) (N : Name → Prop) : Code L :=
  (Code.node handlesAlgebra ⟨N⟩ fun _ => p).stated fun _ => p.handle N

end Handles

end Invariant

end Formula
end NoStepIndex

end
