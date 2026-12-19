module

public import NoStepIndex.Model.Knowledge.Cut

/-! # Knowledge for a measured validity

A well-founded order on the claims is the closing that the model has, with no step: a proof of a
claim may use the claims below it of the knowledge it is proved against (`measured`). A knowledge
consistent for the measured validity is consistent for `V`, by induction on the order and with no
law of `V`. See `docs/consistent-knowledge.md` §1.6.

## Main statements
`measured`, `le_of_le_measured` -/

@[expose] public section

namespace NoStepIndex
namespace Lattice
open Std (le_trans)

/-! ## A hypothesis of the meta-logic -/

section PureImp
variable {L : Type _} [CompleteLattice L]

/-- `x` under the hypothesis `φ`: `x` if `φ` holds, and `⊤` otherwise. -/
def pureImp (φ : Prop) (x : L) : L := sInf fun z => φ ∧ z = x

theorem pureImp_le {φ : Prop} (h : φ) (x : L) : pureImp φ x ≤ x := sInf_le ⟨h, rfl⟩

theorem le_pureImp {φ : Prop} {x z : L} (h : φ → z ≤ x) : z ≤ pureImp φ x :=
  le_sInf fun _ ⟨hφ, e⟩ => e ▸ h hφ

end PureImp

/-! ## The measured validity -/

section Measure
variable {C L : Type _} [CompleteLattice L]

/-- The *measured* validity of the validity `V` for an order on the claims: the claim `c` is valid
at the knowledge `G` when `V G c` holds under the hypothesis that the claims of `G` below `c`
entail theirs. -/
def measured (lt : C → C → Prop) (V : (C → L) → C → L) (G : C → L) (c : C) : L :=
  pureImp (∀ c', lt c' c → G c' ≤ V G c') (V G c)

theorem le_of_le_measured {lt : C → C → Prop} (hwf : WellFounded lt) {V : (C → L) → C → L}
    {G : C → L} (h : Consistent (measured lt V) G) : G ≤ V G := fun c => by
  induction c using hwf.induction with
  | _ c ih => exact le_trans (h c) (pureImp_le ih _)

variable {lt : C → C → Prop} {V : (C → L) → C → L} {u : C → L}

theorem knownAt_measured_le (hwf : WellFounded lt) :
    knownAt u (measured lt V) ≤ V (knownAt u (measured lt V)) :=
  le_of_le_measured hwf knownAt_consistent

end Measure

end Lattice
end NoStepIndex

end
