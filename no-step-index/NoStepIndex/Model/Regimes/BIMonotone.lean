module

public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.Model.Regimes.Monotone

/-! # Knowledge for a monotone validity, in the logic

`NoStepIndex/Model/Regimes/Monotone.lean` on the lattice of families of propositions
(`NoStepIndex/Model/Knowledge/BIKnowledge.lean`), for a validity with `Mono V`. What is known is
the greatest fixed point (`known_eq_gfp`). At a closed cut, `V u c ⊢ u c` for every claim `c`,
what is known unfolds exactly (`knownAt_unfold`), and a family that is valid at itself and lies
inside the cut is known there (`knownAt_coind_mono`). The open world gives the greatest fixed
point (`knownAt_top_eq_gfp`) and the least closed cut the least one (`knownAt_lfp`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI

section
variable {PROP : Type _} [BI PROP] {C : Type _} {V : (C → PROP) → C → PROP}

/-- For a monotone validity, what is known is the greatest fixed point. -/
theorem known_eq_gfp (hV : Mono V) : known V = gfp V := by
  rw [known, Lattice.known_generated_eq_gfp hV, gfp_eq_lattice_gfp]

end

end NoStepIndex

namespace NoStepIndex
open Iris BI

variable {PROP : Type _} [BI PROP] {C : Type _} {u : C → PROP} {V : (C → PROP) → C → PROP}

/-- A closed cut gives an exact solution. -/
theorem knownAt_unfold (hV : Mono V) (hu : ∀ c, V u c ⊢ u c) (c : C) :
    knownAt u V c ⊣⊢ V (knownAt u V) c :=
  knownAt_exact (Lattice.ge_of_eq
    (Lattice.knownAt_eq_apply_of_monotone (mono_iff_monotone.1 hV) hu)) c

/-- Coinduction below a cut, for a monotone validity. -/
theorem knownAt_coind_mono (hV : Mono V) {X : C → PROP} (hX : ∀ c, X c ⊢ V X c)
    (hXu : ∀ c, X c ⊢ u c) (c : C) : X c ⊢ knownAt u V c :=
  Lattice.le_knownAt_of_monotone (mono_iff_monotone.1 hV) hX hXu c

/-- The open world: the greatest fixed point. -/
theorem knownAt_top_eq_gfp (hV : Mono V) : knownAt (⊤ : C → PROP) V = gfp V := by
  rw [knownAt_top, known_eq_gfp hV]

/-- The least closed cut: the least fixed point. -/
theorem knownAt_lfp (hV : Mono V) : knownAt (lfp V) V = lfp V := by
  rw [lfp_eq_lattice_lfp]; exact Lattice.knownAt_lfp (mono_iff_monotone.1 hV)

end NoStepIndex

end
