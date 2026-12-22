module

public import NoStepIndex.Extensions.Model.Knowledge.Retained

/-! # Knowledge and monotone operators

When the validity `V` is monotone, the case of an ordinary coinductive definition, what is known
is its greatest fixed point (`known_generated_eq_gfp`), and at the least closed cut its least
fixed point (`knownAt_lfp`). See `docs/consistent-knowledge.md` §1.5.

The introduction rules of the retained knowledge of any validity are monotone operators `F`: the
knowledge is closed under `F` when each stage already closed under `F` makes what `F` gives valid
(`GeneratedRetained.build`). For a monotone validity it is what is known (`known_eq_retained`). -/

@[expose] public section

namespace NoStepIndex
namespace Lattice
open Std (le_trans le_antisymm le_of_eq)

variable {L : Type _} [CompleteLattice L] {F V : L → L} {u x : L}

theorem known_generated_eq_gfp (hV : Monotone V) : known V = gfp V :=
  le_antisymm (gfp_coind known_consistent)
    (known_coind fun _ _ h => le_trans (gfp_unfold_le hV) (hV h))

theorem le_knownAt_of_monotone (hV : Monotone V) (hx : Consistent V x) (hxu : x ≤ u) :
    x ≤ knownAt u V :=
  le_knownAt hxu fun _ _ hxy => le_trans hx (hV (le_inf hxy hxu))

theorem knownAt_eq_apply_of_monotone (hV : Monotone V) (hu : V u ≤ u) :
    knownAt u V = V (knownAt u V) :=
  knownAt_eq_apply <| le_knownAt_of_monotone hV (hV knownAt_consistent)
    (le_trans (hV knownAt_le) hu)

theorem knownAt_lfp (hV : Monotone V) : knownAt (lfp V) V = lfp V :=
  knownAt_self (le_of_eq (lfp_unfold hV))

theorem lfp_le_knownAt (hV : Monotone V) (hu : V u ≤ u) : lfp V ≤ knownAt u V :=
  lfp_ind (le_of_eq (knownAt_eq_apply_of_monotone hV hu).symm)

/-! ## The introduction rules of the retained knowledge -/

/-- A group of introduction rules `F` may assume itself, and rules checked before it, at the stage
where it is checked. -/
theorem GeneratedRetained.build (hF : Monotone F)
    (h : ∀ y, GeneratedRetained V y → F y ≤ y → F y ≤ V y) (hx : GeneratedRetained V x) :
    F x ≤ x := by
  induction hx with
  | apply hy ih => exact le_trans (hF inf_le_left) (le_inf ih (h _ hy ih))
  | sInf _ ih => exact le_sInf fun y hy => le_trans (hF (sInf_le hy)) (ih y hy)

theorem apply_retained_le (hF : Monotone F)
    (h : ∀ y, GeneratedRetained V y → F y ≤ y → F y ≤ V y) : F (retained V) ≤ retained V :=
  GeneratedRetained.build hF h generatedRetained_retained

/-- The exact condition for closure at every stage. The premise of `GeneratedRetained.build` is
stronger: it is asked of what `F` gives at the whole stage. -/
theorem forall_generatedRetained_apply_le_iff (hF : Monotone F) :
    (∀ x, GeneratedRetained V x → F x ≤ x) ↔
      ∀ x, GeneratedRetained V x → F (retain V x) ≤ V x := by
  constructor
  · exact fun h _ hx => le_trans (h _ hx.apply) inf_le_right
  · intro h x hx
    induction hx with
    | apply hy ih => exact le_inf (le_trans (hF inf_le_left) ih) (h _ hy)
    | sInf _ ih => exact le_sInf fun y hy => le_trans (hF (sInf_le hy)) (ih y hy)

theorem known_eq_retained (hV : Monotone V) : known V = retained V :=
  le_antisymm known_le_retained
    (known_coind fun _ _ ih => le_trans retained_consistent (hV ih))

end Lattice
end NoStepIndex

end
