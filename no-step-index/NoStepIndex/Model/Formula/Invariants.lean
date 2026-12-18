module

public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Inv.Invariants

/-! # Invariants of formulas, and the fragment of their handles

A formula `x` of the rank `r` is a label of the rank `r`, and its invariant in a namespace `N`, a
set of names, is `invAt N r x` (`Model/Inv/Invariants.lean`). The bound of a level of the rank `r`,
`.rank (Rank.succ r)`, contains the rank `r`, so the rules of `invAt` apply under it, with instance
search for the rank and `N ⊆ E` on the mask. The decoder of a level reads that label as the reading
of `x` at the knowledge, so at every level of the rank `r` the invariant of a formula
(`Level.inv_acc`, `Level.inv_alloc`), and the handle of a code (`Code.handle`), are opened and
allocated at every knowledge with the reading, or the meaning, as body. The handle is sealed, as
Iris seals `inv`: irreducible, with its unfolding equation (`Code.handle_eq`), through which its
rules are stated. A native leaf is the native label of the family, so the handle of a native code is
`invP` at the same rank (`Code.native_handle`). The fragment `handles` puts the handles into the
syntax (`handlesAlgebra`, `Handles`): its algebra observes the formula of the child and ignores its
meaning, so the code of a handle (`Code.inv`) does not depend on the knowledge and moves along every
polarity. The installation of the handles is the membership of their algebra (`Handles`, a reducible
name), and their library declares the algebra (`handles_algebraFor`, an instance of `AlgebraFor`,
`Model/Formula/Sum.lean`). For clients: no theorem of the core rests on it. See
`docs/two-foundations.md` §5. -/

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

/-- Open the invariant of a formula at every level of its rank and every knowledge `G`: the body is
the reading of the formula at `G`. -/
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
formula (`handle_eq`). Sealed, as Iris seals `inv`: an irreducible definition, whose rules
(`handle_persistent`, `HasRank.handle`, `handle_acc`, `handle_alloc`, `handle_alloc_self`) are
stated through its unfolding equation. So instance search indexes it by its own constant and not
by the formula of the code, which a code built from abbreviations reduces to, and the proof mode
opens it with the reading of the code (`Model/Formula/ProofMode.lean`); and a proposition given
where a code is expected fails at once, the unifier not unfolding the handle to the cells of the
invariant. -/
@[irreducible] def handle (N : NSet Name) : IProp I B GF := invAt N r p.form

/-- The handle is the invariant of the formula of the code: its unfolding equation. -/
theorem handle_eq (N : NSet Name) : p.handle N = invAt N r p.form := by
  unfold handle
  rfl

/-- The handle is persistent. -/
instance handle_persistent (N : NSet Name) : Persistent (p.handle N) :=
  p.handle_eq N ▸ inferInstanceAs (Persistent (invAt N r p.form))

/-- The handle has the rank above the code's, `Rank.succ r`. -/
instance _root_.NoStepIndex.HasRank.handle {t : I} [RankEq (Rank.succ r) t] (N : NSet Name) :
    HasRank (p.handle N) t :=
  p.handle_eq N ▸ inferInstanceAs (HasRank (invAt N r p.form) t)

/-- Open the invariant of a code at every knowledge `G`: the body is the meaning of the code at `G`.
-/
theorem handle_acc (G : L.Know) (hNE : N ⊆ E) :
    p.handle N ⊢ L.fupdAt G E (E \ N) iprop(p.pred G ∗ (p.pred G -∗ L.fupdAt G (E \ N) E emp)) :=
  p.handle_eq N ▸ p.read G ▸ L.inv_acc p.form G hNE

theorem handle_alloc (G : L.Know) (N : NSet Name) [InfiniteNames N] :
    p.pred G ⊢ L.fupdAt G E E (p.handle N) :=
  p.handle_eq N ▸ p.read G ▸ L.inv_alloc p.form G N

theorem handle_alloc_self (G : L.Know) (N : NSet Name) [InfiniteNames N] :
    (p.handle N -∗ p.pred G) ⊢ L.fupdAt G E E (p.handle N) :=
  p.handle_eq N ▸ p.read G ▸ L.inv_alloc_self p.form G N

/-- The handle of the native code of `P` is the invariant with body `P`, at the same rank. -/
theorem native_handle (P : IProp I B GF) [HasRank P r] :
    (native (L := L) P HasRank.fits).handle N = invP N P (r := r) :=
  handle_eq _ N

end Code

/-! ## The fragment of the handles -/

/-- The fragment of the handles: an operation is a namespace, with one child. -/
abbrev handles : Fragment.{x} := ⟨ULift.{x} (NSet Name), fun _ _ => PUnit⟩

section Handles

/-- The algebra of the handles at the rank `r`: the node of `N` is the handle of the invariant of
the formula of its child in `N`; the meaning of the child is ignored. -/
def handlesAlgebra : Algebra S A B GF r handles.{max u v} where
  eval N kids _ := invAt N.down r (kids ⟨⟩)
  fits _ _ _ _ := HasRank.fits

/-- The handles, a fragment of the node signature, are installed at the level `L`: the algebra at
their slot is `handlesAlgebra`. A reducible name of the membership of the algebra, so that
instance search finds the installation where it finds the membership, at a level built from a
family of algebras by `Level.ground_algebraIn`. -/
abbrev Handles (L : Level S A B GF r) [FragmentIn handles.{max u v} S] : Prop :=
  AlgebraIn L handlesAlgebra

/-- The library of the handles declares their algebra, at every pair of signatures with the
ghost state of invariants of their formulas. -/
instance handles_algebraFor : AlgebraFor handles.{max u v} S A B GF r handlesAlgebra :=
  ⟨⟩

variable {L : Level S A B GF r} [FragmentIn handles.{max u v} S] [Handles L]

/-- The code of the handle of the invariant of `p` in `N`, whose meaning is the handle at every
knowledge, by its unfolding equation. -/
abbrev Code.inv (p : Code L) (N : NSet Name) : Code L :=
  (Code.node handlesAlgebra ⟨N⟩ fun _ => p).stated (fun _ => p.handle N)
    (funext fun _ => (p.handle_eq N).symm)

end Handles

end Invariant

end Formula
end NoStepIndex

end
