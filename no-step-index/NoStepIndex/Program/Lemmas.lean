import NoStepIndex.Inv.FUpd

/-! # Auxiliary facts for the program logic

Small facts that belong with the invariant library (`Inv/NSet.lean`, `Inv/FUpd.lean`) and that
the program logic needs: the empty set on the left of a union, inclusion and disjointness of the
empty set, two big separating conjunctions, and a form of `fupd_lift` whose masks are given up
to equality. -/

namespace NoStepIndex

namespace NSet
variable {Nm : Type _}

/-- The empty set is a left unit of union. -/
theorem empty_union (S : NSet Nm) : union empty S = S :=
  ext fun _ => ⟨fun h => h.elim False.elim id, Or.inr⟩

/-- The empty set is included in every set. -/
theorem empty_subset (S : NSet Nm) : Subset empty S :=
  fun _ h => h.elim

/-- The empty set is disjoint from every set. -/
theorem disjoint_empty_left (S : NSet Nm) : Disjoint empty S :=
  fun _ h _ => h

end NSet

open Iris BI

section bigSepL

variable {PROP : Type _} [BI PROP] {A : Type _} {l : List A} {X Y : A → PROP}

/-- Introducing a disjunction under a big separating conjunction. -/
theorem bigSepL_or_intro_r : ([∗list] x ∈ l, Y x) ⊢ [∗list] x ∈ l, iprop(X x ∨ Y x) :=
  BigSepL.bigSepL_mono fun _ => or_intro_r

/-- Eliminating a conjunction under a big separating conjunction. -/
theorem bigSepL_and_elim_r : ([∗list] x ∈ l, iprop(X x ∧ Y x)) ⊢ [∗list] x ∈ l, Y x :=
  BigSepL.bigSepL_mono fun _ => and_elim_r

end bigSepL

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

/-- `fupd_lift` with the lifted masks given up to equality. -/
theorem fupd_lift_eq {S T F E₁ E₂ E₁' E₂' : NSet Nm} {d : K → PROP} {P : PROP}
    (hST : NSet.Disjoint S T) (hF : NSet.Disjoint E₁ F) (h₁ : NSet.union E₁ F = E₁')
    (h₂ : NSet.union E₂ F = E₂') :
    fupd S d E₁ E₂ P ⊢ fupd (NSet.union S T) d E₁' E₂' P :=
  h₁ ▸ h₂ ▸ fupd_lift hST hF

end NoStepIndex
