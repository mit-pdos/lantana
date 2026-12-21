module

public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Inv.Invariants

/-! # Invariants of formulas, and the fragment of their handles

A formula of the rank `r` is a label of the rank `r`, and the bound of a level of the rank `r`
contains `r`, so that at every level and knowledge the invariant of a formula opens to its reading
and the handle of a code (`Code.handle`) to its meaning. The fragment `handles` puts the handles
into the syntax; its algebra ignores the meaning of the child, so that the code of a handle
(`Code.inv`) does not depend on the knowledge. See `docs/two-foundations.md` §5.

## Main statements
`Code.handle_acc`, `Code.handle_alloc`, `Code.native_handle` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v x

section Invariant
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}

variable {N E : NSet Name}

/-! ## The invariant of a formula -/

section Level
variable (L : Level S A B GF r)

theorem Level.inv_acc (x : L.Fm) (G : L.Know) (hNE : N ⊆ E) :
    invAt N r x ⊢
      L.fupdAt G E (E \ N) iprop(L.eval G x ∗ (L.eval G x -∗ L.fupdAt G (E \ N) E emp)) :=
  L.interp_self G x ▸ invAt_acc x hNE

theorem Level.inv_alloc_self (x : L.Fm) (G : L.Know) (N : NSet Name) [InfiniteNames N] :
    (invAt N r x -∗ L.eval G x) ⊢ L.fupdAt G E E (invAt N r x) :=
  L.interp_self G x ▸ invAt_alloc_self x N

theorem Level.inv_alloc (x : L.Fm) (G : L.Know) (N : NSet Name) [InfiniteNames N] :
    L.eval G x ⊢ L.fupdAt G E E (invAt N r x) :=
  L.interp_self G x ▸ invAt_alloc x N

end Level

/-! ## The invariant of a code -/

namespace Code
variable {L : Level S A B GF r} (p : Code L)

/-- The handle of the invariant of the code `p` in the namespace `N`: the invariant of its
formula. Sealed, as Iris seals `inv`, so that instance search indexes it by its own constant and
not by the formula that a code reduces to, and so that a proposition given where a code is
expected fails at once. -/
@[irreducible] def handle (N : NSet Name) : IProp I B GF := invAt N r p.form

theorem handle_eq (N : NSet Name) : p.handle N = invAt N r p.form := by
  unfold handle
  rfl

instance handle_persistent (N : NSet Name) : Persistent (p.handle N) :=
  p.handle_eq N ▸ inferInstanceAs (Persistent (invAt N r p.form))

instance _root_.NoStepIndex.HasRank.handle {t : I} [RankEq (Rank.succ r) t] (N : NSet Name) :
    HasRank (p.handle N) t :=
  p.handle_eq N ▸ inferInstanceAs (HasRank (invAt N r p.form) t)

theorem handle_acc (G : L.Know) (hNE : N ⊆ E) :
    p.handle N ⊢ L.fupdAt G E (E \ N) iprop(p.pred G ∗ (p.pred G -∗ L.fupdAt G (E \ N) E emp)) :=
  p.handle_eq N ▸ p.read G ▸ L.inv_acc p.form G hNE

theorem handle_alloc (G : L.Know) (N : NSet Name) [InfiniteNames N] :
    p.pred G ⊢ L.fupdAt G E E (p.handle N) :=
  p.handle_eq N ▸ p.read G ▸ L.inv_alloc p.form G N

theorem handle_alloc_self (G : L.Know) (N : NSet Name) [InfiniteNames N] :
    (p.handle N -∗ p.pred G) ⊢ L.fupdAt G E E (p.handle N) :=
  p.handle_eq N ▸ p.read G ▸ L.inv_alloc_self p.form G N

theorem native_handle (P : IProp I B GF) [HasRank P r] :
    (native (L := L) P HasRank.fits).handle N = invP N P (r := r) :=
  handle_eq _ N

end Code

/-! ## The fragment of the handles -/

/-- The fragment of the handles: an operation is a namespace, with one child. -/
abbrev handles : Fragment.{x} := ⟨ULift.{x} (NSet Name), fun _ _ => PUnit⟩

section Handles

/-- The algebra of the handles: the node of `N` is the invariant in `N` of its child's formula. -/
def handlesAlgebra : Algebra S A B GF r handles.{max u v} where
  eval N kids _ := invAt N.down r (kids ⟨⟩)
  fits _ _ _ _ := HasRank.fits

/-- The handles are installed at the level `L`. A reducible name of the membership of the
algebra, so that instance search finds the installation where it finds the membership. -/
abbrev Handles (L : Level S A B GF r) [FragmentIn handles.{max u v} S] : Prop :=
  AlgebraIn L handlesAlgebra

instance handles_algebraFor : AlgebraFor handles.{max u v} S A B GF r handlesAlgebra :=
  ⟨⟩

variable {L : Level S A B GF r} [FragmentIn handles.{max u v} S] [Handles L]

/-- The code of the handle of the invariant of `p` in `N`. -/
abbrev Code.inv (p : Code L) (N : NSet Name) : Code L :=
  (Code.node handlesAlgebra ⟨N⟩ fun _ => p).stated (fun _ => p.handle N)
    (funext fun _ => (p.handle_eq N).symm)

end Handles

end Invariant

end Formula
end NoStepIndex

end
