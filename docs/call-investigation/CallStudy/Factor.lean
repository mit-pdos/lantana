import NoStepIndex.Model.Order.GPaco

/-! Factor a step with two kinds of progress into an ordinary GPaco proof
with assumptions and a greatest fixed point for the recursive assumptions.
The algebra here needs neither a program logic nor compatibility of the closure. -/

namespace NoStepIndex.CallStudy
open Lattice
open Std (le_trans le_antisymm le_refl le_of_eq)

variable {L : Type _} [CompleteLattice L] {F G C A : L → L} {h r g : L}

/-- After progress, both hypotheses are available. Solve for the family used in calls. -/
def after (F C A : L → L) (h : L) : L :=
  gfp fun X => gupaco F C (h ⊔ A X)

/-- Only the immediate hypotheses and the interpreted calls are available at entry. -/
def relative (F C A : L → L) (r g : L) : L :=
  gpaco F C (r ⊔ A (after F C A (g ⊔ r))) g

theorem after_unfold (hf : Monotone F) (ha : Monotone A) :
    after F C A h = gupaco F C (h ⊔ A (after F C A h)) :=
  gfp_unfold (fun _ _ hx => gupaco_monotone hf (sup_le_sup_left (ha hx)))

/-- Discharge raw assumptions by a guard in a possibly larger ambient system.
The premise concerns a single family X. No monotonicity of A is needed here. -/
theorem discharge {X : L} (hg : Monotone G) (hc : Monotone C)
    (inc : ∀ Y, F Y ≤ G Y) (body : X ≤ gupaco F C (h ⊔ A X)) (guarded : A X ≤ G X) :
    X ≤ gupaco G C h := by
  refine gpaco_cofix hg hc fun g' h₁ h₂ => ?_
  have call : A X ≤ gpaco G C h g' :=
    le_trans guarded (le_trans (hg (le_trans h₂ gpaco_base)) (gpaco_step hg))
  exact le_trans body (le_trans (gpaco_mono inc)
    (le_trans (gupaco_monotone hg (sup_le gpaco_base call)) (gpaco_gupaco hg hc)))

/-- Exact elimination test, even for raw generators without any structural laws. -/
theorem eliminate_iff (hf : Monotone F) (hc : Monotone C) (ha : Monotone A) :
    after F C A h ≤ gupaco F C h ↔ A (after F C A h) ≤ gupaco F C h := by
  have eq := after_unfold (C := C) (h := h) hf ha
  exact ⟨fun hx => le_trans le_sup_right (le_trans gpaco_base (le_trans (le_of_eq eq.symm) hx)),
    fun hx => le_trans (le_of_eq eq)
      (le_trans (gupaco_monotone hf (sup_le gpaco_base hx)) (gpaco_gupaco hf hc))⟩

/-- The combined step is the join of the two generators up to structural rules. -/
structure Split (F G C A : L → L) : Prop where
  phys : ∀ X, F X ≤ G X
  call : ∀ X, A X ≤ G X
  cases : ∀ X Z, F X ≤ Z → A X ≤ Z → C Z ≤ Z → G X ≤ Z

theorem after_eq (hf : Monotone F) (hg : Monotone G) (hc : Monotone C)
    (ha : Monotone A) (s : Split F G C A) :
    after F C A h = gupaco G C h := by
  refine le_antisymm (discharge hg hc s.phys (le_of_eq (after_unfold hf ha)) (s.call _)) ?_
  apply gfp_coind
  refine gpaco_cofix hf hc fun g' _ hd => ?_
  have un := gpaco_unfold (clo := C) (r := h) (g := h) hg
  rw [sup_idem] at un
  refine le_trans un (rclo_ind (sup_le (s.cases _ _ ?_ ?_ (clo_gpaco_le hc))
    (le_trans le_sup_left gpaco_base)) (clo_gpaco_le hc))
  · exact le_trans (hf (le_trans hd gpaco_base)) (gpaco_step hf)
  · exact le_trans le_sup_right gpaco_base

/-- Factorization includes arbitrary unequal initial and guarded assumptions. -/
theorem relative_eq (hf : Monotone F) (hg : Monotone G) (hc : Monotone C)
    (ha : Monotone A) (s : Split F G C A) :
    relative F C A r g = gpaco G C r g := by
  unfold relative
  rw [after_eq hf hg hc ha s]
  let D := gupaco G C (g ⊔ r)
  refine le_antisymm ?_ ?_
  · have now : r ⊔ A D ≤ gpaco G C r g :=
      sup_le gpaco_base (le_trans (s.call _) (gpaco_step_gen hg))
    exact le_trans (gpaco_mono s.phys)
      (le_trans (gpaco_monotone hg now (le_trans le_sup_left gpaco_base)) (gpaco_gpaco hg hc))
  · have next : D ≤ gupaco F C (g ⊔ (r ⊔ A D)) := by
      have eq := after_unfold (C := C) (h := g ⊔ r) hf ha
      rw [after_eq hf hg hc ha s] at eq
      exact le_trans (le_of_eq eq) (gupaco_monotone hf
        (sup_le (sup_le le_sup_left (le_trans le_sup_left le_sup_right))
          (le_trans le_sup_right le_sup_right)))
    refine le_trans (gpaco_unfold hg)
      (rclo_ind (sup_le (s.cases _ _ ?_ ?_ (clo_gpaco_le hc))
        (le_trans le_sup_left gpaco_base)) (clo_gpaco_le hc))
    · exact le_trans (hf next) (gpaco_step_gen hf)
    · exact le_trans le_sup_right gpaco_base

end NoStepIndex.CallStudy
