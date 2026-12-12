/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.ProgramLogic.Coinduction.GPaco

/-! # Parameterized coinduction on an indexed candidate

`Lattice.gpaco_cofix_indexed` is `NoStepIndex.Lattice.gpaco_cofix` for families of propositions,
at the candidate family that is `I x` at the argument `a x`: the form of the loops of `lWP` and
of its interfaces (`lwp_cofix_indexed`, `lwpI_cofix_indexed`). -/

@[expose] public section

namespace Lantana.Lattice
open Iris Iris.BI NoStepIndex NoStepIndex.Lattice

variable {PROP Arg A : Type _} [BI PROP]

/-- `gpaco_cofix` for the candidate family that is `I x` at `a x`. -/
theorem gpaco_cofix_indexed {F clo : (Arg → PROP) → Arg → PROP} (hF : Monotone F)
    (hclo : Monotone clo) {r g : Arg → PROP} {I : A → PROP} {a : A → Arg}
    (h : ∀ g', g ≤ g' → (∀ x, I x ⊢ g' (a x)) → ∀ x, I x ⊢ gpaco F clo r g' (a x)) (x : A) :
    I x ⊢ gpaco F clo r g (a x) := by
  have hl : ∀ y, I y ⊢ iprop(∃ z, ⌜a y = a z⌝ ∧ I z) := fun y =>
    (and_intro (pure_intro rfl) .rfl).trans
      (exists_intro (Ψ := fun z => iprop(⌜a y = a z⌝ ∧ I z)) y)
  refine (hl x).trans (pi_le_iff_entails.1 (gpaco_cofix (l := fun b => iprop(∃ z, ⌜b = a z⌝ ∧ I z))
    hF hclo fun g' hg hl' => pi_le_iff_entails.2 fun b => ?_) (a x))
  refine exists_elim fun y => pure_elim_left fun hb => ?_
  subst hb
  exact h g' hg (fun z => (hl z).trans (hl' _)) y

end Lantana.Lattice
