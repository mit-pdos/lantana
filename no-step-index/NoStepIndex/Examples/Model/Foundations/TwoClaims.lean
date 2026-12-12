module

public import NoStepIndex.Model.Knowledge.Knowledge

/-! # Two claims, by knowledge alone

Consistent knowledge on its own, with no rank, no logic and no program: the lattice of the sets of
claims `Bool → Prop`, and a validity with no law (`NoStepIndex/Model/Knowledge/Knowledge.lean`;
`docs/consistent-knowledge.md`, §1.2).
There are two claims. The first (`false`) is valid at every knowledge; the second (`true`) is
valid at a knowledge exactly when the knowledge omits it (`valid`). The second claim refers to
itself negatively, so no knowledge is the set of the claims valid at it. What is known, the meet
of the knowledges that `valid` generates, is defined all the same, and it is useful: it keeps the
claim that is valid and rejects the one that refers to itself.

* `first_known`: the first claim is known. It is valid at every knowledge, and a meet keeps it.
* `second_not_known`: the second claim is not known. What is known is consistent, so if it held
  the second claim, the second claim would be valid at it, and it would omit it.
* `no_solution`: no knowledge `X` is equal to `valid X`: at such an `X` the second claim would be
  in `X` exactly when it is not. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Foundations.TwoClaims
open Lattice

/-- The validity on the sets of the two claims: the first claim (`false`) is valid at every
knowledge, and the second (`true`) is valid at `X` exactly when `X` omits it. -/
def valid (X : Bool → Prop) : Bool → Prop
  | false => True
  | true => ¬X true

/-- **The first claim is known**: it is valid at every knowledge, and a meet keeps it
(`known_mem`). -/
theorem first_known : known valid false :=
  known_mem (S := fun X : Bool → Prop => X false)
    (fun _ h => prop_sInf_iff.mpr fun _ ⟨X, hX, e⟩ => e ▸ h X hX) fun _ _ => trivial

/-- **The second claim is not known**: what is known is consistent, so if it held the second claim,
the second claim would be valid at it, and it would omit it. -/
theorem second_not_known : ¬known valid true := fun h =>
  set_le_iff.mp known_consistent true h h

/-- **No knowledge is a fixed point** of `valid`: at `X = valid X` the second claim would be in
`X` exactly when it is not. -/
theorem no_solution (X : Bool → Prop) : X ≠ valid X := fun e =>
  have h : X true ↔ ¬X true := Iff.of_eq (congrFun e true)
  have hn : ¬X true := fun hx => h.mp hx hx
  hn (h.mpr hn)

end Foundations.TwoClaims
end NoStepIndex

end
