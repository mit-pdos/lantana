module

public import NoStepIndex.Model.Knowledge.Strata

/-! # Two levels of knowledge

Knowledge along a well-founded order (`Model/Knowledge/Strata.lean`) with two levels, `false`
below `true`, each a set of claims `Nat → Prop`. A claim `n` is valid at the lower level when
`n = 0`; at the upper level when the lower knowledge holds `n` and the upper knowledge omits
`n + 1`, a negative reference to itself. The upper knowledge is what is known for its validity at
the lower knowledge (`upper_eq`), and by consistency at both levels it holds only `0`
(`upper_zero`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Knowledge.Strata
open Lattice

/-- The order of the levels: `false` below `true`. -/
def Below (a b : Bool) : Prop := a = false ∧ b = true

theorem acc_false : Acc Below false := ⟨_, fun _ h => Bool.noConfusion h.2⟩

theorem below_wf : WellFounded Below :=
  ⟨fun | false => acc_false | true => ⟨_, fun _ h => h.1 ▸ acc_false⟩⟩

/-- The validity of each level, reading the knowledge `lower` of the levels below. -/
def valid : (r : Bool) → (∀ s, Below s r → Nat → Prop) → (Nat → Prop) → Nat → Prop
  | false, _, _ => fun n => n = 0
  | true, lower, X => fun n => lower false ⟨rfl, rfl⟩ n ∧ ¬X (n + 1)

/-- The knowledge of the two levels, with the generated knowledges admissible. -/
abbrev K : (r : Bool) → Nat → Prop :=
  knownStrat below_wf (fun r lower => Generated (valid r lower)) valid

theorem upper_eq : K true = known (valid true fun s _ => K s) :=
  (knownStrat_eq true).trans knownAmong_generated

theorem upper_zero {n : Nat} (h : K true n) : n = 0 :=
  set_le_iff.mp (knownStrat_generated_consistent false) n
    (set_le_iff.mp (knownStrat_generated_consistent true) n h).1

end Knowledge.Strata
end NoStepIndex

end
