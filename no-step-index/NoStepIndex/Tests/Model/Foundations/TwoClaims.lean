module

public import NoStepIndex.Model.Knowledge.Knowledge

/-! # Two claims, by knowledge alone

Consistent knowledge on its own, with no rank, no logic and no program: the lattice of the sets
of claims `Bool → Prop` and a validity with no law (`docs/two-foundations.md` §3,
`docs/consistent-knowledge.md` §1.2). The first claim (`false`) is valid at every knowledge; the
second (`true`) is valid at a knowledge exactly when the knowledge omits it. The second refers to
itself negatively, so no knowledge is the set of the claims valid at it. What is known, the meet
of the knowledges that `valid` generates, is defined all the same: it keeps the first claim and
rejects the second.

Main statements: `first_known`, `second_not_known`, `no_solution`. -/

@[expose] public section

namespace NoStepIndex
namespace Tests.Model.Foundations.TwoClaims
open Lattice

/-- The validity on the sets of the two claims: the first claim (`false`) is valid at every
knowledge, and the second (`true`) is valid at `G` exactly when `G` omits it. -/
def valid (G : Bool → Prop) : Bool → Prop
  | false => True
  | true => ¬G true

/-- The first claim is known: it is valid at every knowledge, and a meet keeps it
(`known_mem`). -/
theorem first_known : known valid false :=
  known_mem (S := fun G : Bool → Prop => G false)
    (fun _ h => prop_sInf_iff.mpr fun _ ⟨G, hG, e⟩ => e ▸ h G hG) fun _ _ => trivial

/-- The second claim is not known: what is known is consistent, so if it held the second claim,
the second claim would be valid at it, and it would omit it. -/
theorem second_not_known : ¬known valid true := fun h =>
  set_le_iff.mp known_consistent true h h

/-- No knowledge is a fixed point of `valid`: at `G = valid G` the second claim would be in
`G` exactly when it is not. -/
theorem no_solution (G : Bool → Prop) : G ≠ valid G := fun e =>
  have h : G true ↔ ¬G true := Iff.of_eq (congrFun e true)
  have hn : ¬G true := fun hG => h.mp hG hG
  hn (h.mpr hn)

end Tests.Model.Foundations.TwoClaims
end NoStepIndex

end
