module

public import NoStepIndex.Model.Knowledge.Knowledge

/-! # Two claims, by knowledge alone

Consistent knowledge alone, on the sets of claims `Bool → Prop`, at a validity with no fixed point
(`no_solution`): what is known is defined all the same, keeps the first claim (`first_known`) and
rejects the second (`second_not_known`). See `docs/two-foundations.md` §3. -/

@[expose] public section

namespace NoStepIndex
namespace Tests.Model.Foundations.TwoClaims
open Lattice

/-- The first claim is valid at every knowledge; the second at `G` exactly when `G` omits it. -/
def valid (G : Bool → Prop) : Bool → Prop
  | false => True
  | true => ¬G true

theorem first_known : known valid false :=
  known_mem (S := fun G : Bool → Prop => G false)
    (fun _ h => prop_sInf_iff.mpr fun _ ⟨G, hG, e⟩ => e ▸ h G hG) fun _ _ => trivial

theorem second_not_known : ¬known valid true := fun h =>
  set_le_iff.mp known_consistent true h h

theorem no_solution (G : Bool → Prop) : G ≠ valid G := fun e =>
  have h : G true ↔ ¬G true := Iff.of_eq (congrFun e true)
  have hn : ¬G true := fun hG => h.mp hG hG
  hn (h.mpr hn)

end Tests.Model.Foundations.TwoClaims
end NoStepIndex

end
