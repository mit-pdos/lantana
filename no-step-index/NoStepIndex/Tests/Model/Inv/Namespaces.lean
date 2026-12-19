module

public import NoStepIndex.Model.Inv.Namespaces
public import NoStepIndex.Model.Inv.Invariants

/-! # Invariants in namespaces

Iris-Lean's namespaces as the namespaces of invariants (`Model/Inv/Namespaces.lean`), at any rank
type, any interpretation that reads the native labels and any bound that contains the ranks of the
bodies. An invariant is allocated in a namespace, which instance search finds infinite
(`InfiniteNames.nclose`), and two invariants in the namespaces `N .@ "left"` and
`N .@ "right"` below `N` are opened at once with `invP_acc`. Every side condition on masks and
namespaces is closed by `solve_ndisj`: the first opening asks `↑(N .@ "left") ⊆ E`, from the
hypothesis `↑N ⊆ E`, and the second `↑(N .@ "right") ⊆ E \ ↑(N .@ "left")`, which also asks the
two namespaces to be disjoint. A namespace deeper below `N` is disjoint from what the namespace
above it is disjoint from. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Inv.Namespaces
open Iris Iris.BI Iris.ProofMode

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U] [NativeLabel U]
  {D : (r : I) → LabelAt B GF U r → IProp I B GF} [ReadsNative D] {β : Bound I}
  {P Q R : IProp I B GF} {r s : I} [HasRank P r] [HasRank Q s] [RankIn r β] [RankIn s β]

/-- Two invariants allocated below a namespace `N` that the mask `E` contains, then opened at
once: the second at the mask that the first leaves. -/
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

/-- The same from the full mask, in namespaces below the root: the side conditions hold with no
hypothesis. -/
example : P ∗ Q ∗ (P ∗ Q -∗ P ∗ Q ∗ R) ⊢ fupd β (dec D) NSet.univ NSet.univ R := by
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
disjoint from: `solve_ndisj` climbs to `N .@ "left"`, then to `N` (`ndot_preserve_disjoint_left`,
`ndot_preserve_disjoint_right`). -/
example (N : Namespace) {E : NSet Name} (h : ↑N ## E) :
    (↑((N.@"left").@"a") : NSet Name) ## ↑(N.@"right") ∧
      E ## (↑((N.@"left").@"a") : NSet Name) :=
  ⟨by solve_ndisj, by solve_ndisj⟩

end Tests.Model.Inv.Namespaces
end NoStepIndex

end
