module

public import NoStepIndex.Model.Inv.Namespaces
public import NoStepIndex.Model.Inv.Invariants

/-! # Invariants in namespaces

Invariants allocated in Iris-Lean's namespaces and opened at once, with every side condition on
masks and namespaces closed by `solve_ndisj`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Inv.Namespaces
open Iris Iris.BI Iris.ProofMode

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U] [NativeLabel U]
  {D : (r : I) → LabelAt B GF U r → IProp I B GF} [ReadsNative D] {β : Bound I}
  {P Q R : IProp I B GF} {r s : I} [HasRank P r] [HasRank Q s] [RankIn r β] [RankIn s β]

/-- Two invariants below a namespace `N ⊆ E`, opened at once. -/
example (N : Namespace) {E : NSet Name} (hN : ↑N ⊆ E) :
    P ∗ Q ∗ (P ∗ Q -∗ P ∗ Q ∗ R) ⊢ fupd β (dec D) E E R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc ↑(N.@"left") $$ HP with #Hl
  imod invP_alloc ↑(N.@"right") $$ HQ with #Hr
  imod invP_acc (by solve_ndisj) $$ Hl with ⟨HP, Hclose⟩
  imod invP_acc (by solve_ndisj) $$ Hr with ⟨HQ, Hclose'⟩
  icases Huse $$ [$HP $HQ] with ⟨HP, HQ, HR⟩
  imod Hclose' $$ HQ
  imod Hclose $$ HP
  imodintro
  iexact HR

/-- The same at the full mask, below the root, with no hypothesis. -/
example : P ∗ Q ∗ (P ∗ Q -∗ P ∗ Q ∗ R) ⊢ fupd β (dec D) ⊤ ⊤ R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc ↑(nroot.@"left") $$ HP with #Hl
  imod invP_alloc ↑(nroot.@"right") $$ HQ with #Hr
  imod invP_acc (by solve_ndisj) $$ Hl with ⟨HP, Hclose⟩
  imod invP_acc (by solve_ndisj) $$ Hr with ⟨HQ, Hclose'⟩
  icases Huse $$ [$HP $HQ] with ⟨HP, HQ, HR⟩
  imod Hclose' $$ HQ
  imod Hclose $$ HP
  imodintro
  iexact HR

/-- A namespace two levels below `N` is disjoint from the other side of `N` and from what `N` is
disjoint from. -/
example (N : Namespace) {E : NSet Name} (h : ↑N ## E) :
    (↑((N.@"left").@"a") : NSet Name) ## ↑(N.@"right") ∧
      E ## (↑((N.@"left").@"a") : NSet Name) :=
  ⟨by solve_ndisj, by solve_ndisj⟩

end Tests.Model.Inv.Namespaces
end NoStepIndex

end
