module

public import NoStepIndex.Model.Inv.Invariants

/-! # Opening invariants in the proof mode

The invariants of `Model/Inv/Invariants.lean`, over any registry: open an invariant with
`imod inv_acc`, use its body, close it; and two nested invariants, the inner handle stored in the
outer body and opened while the outer one is open. Opening asks two things: the namespace is in
the mask (`N ⊆ E`), and the cells that can hold the label are cells of the domain. Two invariants
are open at once when their namespaces are disjoint (`N ## N'`): the mask after the first opening
is `E \ N`, which contains `N'`. -/

@[expose] public section

namespace NoStepIndex
namespace Inv.Opening
open Iris BI Iris.ProofMode Registry Iris.Std.LawfulSet

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Ce Nm K : Type _}
  [Registry PROP Ce Nm K]
variable {S : NSet Ce} {E N : NSet Nm} {d : K → PROP} {c : K}

/-- Open an invariant, run a basic update on its body that also produces `Q`, close it. -/
example {Q : PROP} (hS : ∀ k, admits (PROP := PROP) k c → k ∈ S) (hNE : N ⊆ E) :
    inv N c ∗ (d c ==∗ d c ∗ Q) ⊢ fupd S d E E Q := by
  iintro ⟨#Hinv, Hstep⟩
  imod inv_acc hS hNE $$ Hinv with ⟨Hd, Hclose⟩
  imod Hstep $$ Hd with ⟨Hd, HQ⟩
  imod Hclose $$ Hd
  imodintro
  iexact HQ

/-- Nested invariants: the outer body holds the handle of the inner one, in a disjoint
namespace, which is opened while the outer one is open (at the mask `E ∖ N`). -/
example {N' : NSet Nm} {c' : K} {Q : PROP} (hS : ∀ k, admits (PROP := PROP) k c → k ∈ S)
    (hNE : N ⊆ E) (hS' : ∀ k, admits (PROP := PROP) k c' → k ∈ S) (hN'E : N' ⊆ E)
    (hNN' : N ## N') (hbody : d c ⊢ inv N' c' ∗ d c) :
    inv N c ∗ (d c ∗ d c' -∗ d c ∗ d c' ∗ Q) ⊢ fupd S d E E Q := by
  have hN'E' : N' ⊆ E \ N := NSet.subset_diff_of_disjoint hN'E (disjoint_symm hNN')
  iintro ⟨#Hinv, Huse⟩
  imod inv_acc hS hNE $$ Hinv with ⟨Hd, Hclose⟩
  icases hbody $$ Hd with ⟨#Hinv', Hd⟩
  imod inv_acc hS' hN'E' $$ Hinv' with ⟨Hd', Hclose'⟩
  icases Huse $$ [$Hd $Hd'] with ⟨Hd, Hd', HQ⟩
  imod Hclose' $$ Hd'
  imod Hclose $$ Hd
  imodintro
  iexact HQ

end Inv.Opening
end NoStepIndex

end
