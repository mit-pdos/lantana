module

public import NoStepIndex.Model.Knowledge.Strata

/-! # Two strata of knowledge

Knowledge along a well-founded order (`Model/Knowledge/Strata.lean`) with two strata, `false`
below `true`, each a set of claims `Nat → Prop`. A claim `n` is valid at the lower stratum when
`n = 0`; at the upper stratum when the lower knowledge holds `n` and the upper knowledge omits
`n + 1`, a negative reference to itself. The upper knowledge is what is known for its validity at
the lower knowledge (`upper_eq`), and by consistency at both strata it holds only `0`
(`upper_zero`). -/

@[expose] public section

namespace NoStepIndex
namespace Tests.Model.Knowledge.Strata
open Lattice

/-- The order of the strata: `false` below `true`. -/
def Below (s r : Bool) : Prop := s = false ∧ r = true

theorem acc_false : Acc Below false := ⟨_, fun _ h => Bool.noConfusion h.2⟩

theorem below_wf : WellFounded Below :=
  ⟨fun | false => acc_false | true => ⟨_, fun _ h => h.1 ▸ acc_false⟩⟩

/-- The validity of each stratum, reading the knowledge `lower` of the strata below. -/
def valid : (r : Bool) → (∀ s, Below s r → Nat → Prop) → (Nat → Prop) → Nat → Prop
  | false, _, _ => fun n => n = 0
  | true, lower, G => fun n => lower false ⟨rfl, rfl⟩ n ∧ ¬G (n + 1)

/-- The knowledge of the two strata, with the generated knowledges admissible. -/
abbrev Known : (r : Bool) → Nat → Prop :=
  knownStrat below_wf (fun r lower => Generated (valid r lower)) valid

theorem upper_eq : Known true = known (valid true fun s _ => Known s) :=
  (knownStrat_eq true).trans knownAmong_generated

theorem upper_zero {n : Nat} (h : Known true n) : n = 0 :=
  set_le_iff.mp (knownStrat_generated_consistent false) n
    (set_le_iff.mp (knownStrat_generated_consistent true) n h).1

end Tests.Model.Knowledge.Strata
end NoStepIndex

end
