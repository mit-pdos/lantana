import NoStepIndex.Model.Inv.Invariants

/-! # Opening invariants in the proof mode

The invariants of `Model/Inv/Invariants.lean`, over any registry: open an invariant with
`imod inv_acc`, use its body, close it; and two nested invariants, the inner handle stored in the
outer body and opened while the outer one is open. -/

namespace NoStepIndex
namespace Inv.Opening
open Iris BI Iris.ProofMode Registry

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {S E N : NSet Nm} {d : K → PROP} {c : K}

/-- Open an invariant, run a basic update on its body that also produces `Q`, close it. -/
example {Q : PROP} (hNS : NSet.Subset N S) (hNE : NSet.Subset N E) :
    inv N c ∗ (d c ==∗ d c ∗ Q) ⊢ fupd S d E E Q := by
  iintro ⟨#Hinv, Hstep⟩
  imod inv_acc hNS hNE $$ Hinv with ⟨Hd, Hclose⟩
  imod Hstep $$ Hd with ⟨Hd, HQ⟩
  imod Hclose $$ Hd
  imodintro
  iexact HQ

/-- Nested invariants: the body of the outer invariant `c` holds the handle of the inner one
`c'`, in a disjoint namespace. Open the outer, copy the handle out, open the inner while the
outer is still open (at the mask `E ∖ N`), use both bodies, close the inner, then the outer. -/
example {N' : NSet Nm} {c' : K} {Q : PROP} (hNS : NSet.Subset N S) (hNE : NSet.Subset N E)
    (hN'S : NSet.Subset N' S) (hN'E : NSet.Subset N' E) (hNN' : NSet.Disjoint N N')
    (hbody : d c ⊢ inv N' c' ∗ d c) :
    inv N c ∗ (d c ∗ d c' -∗ d c ∗ d c' ∗ Q) ⊢ fupd S d E E Q := by
  have hN'E' : NSet.Subset N' (NSet.diff E N) := fun k h => ⟨hN'E k h, fun h' => hNN' k h' h⟩
  iintro ⟨#Hinv, Huse⟩
  imod inv_acc hNS hNE $$ Hinv with ⟨Hd, Hclose⟩
  icases hbody $$ Hd with ⟨#Hinv', Hd⟩
  imod inv_acc hN'S hN'E' $$ Hinv' with ⟨Hd', Hclose'⟩
  icases Huse $$ [Hd Hd'] with ⟨Hd, Hd', HQ⟩
  · isplitl [Hd]
    · iexact Hd
    · iexact Hd'
  imod Hclose' $$ Hd'
  imod Hclose $$ Hd
  imodintro
  iexact HQ


end Inv.Opening
end NoStepIndex
