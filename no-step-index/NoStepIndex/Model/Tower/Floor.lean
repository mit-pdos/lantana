import NoStepIndex.Model.Tower.Fits

/-! # The floor of a proposition at a rank

`floor s P := lift s (repr s P)` is the greatest proposition below `P` that fits at `s`
(`docs/two-foundations.md` §2): it fits at `s` (`fits_floor`), entails `P` (`floor_elim`), and
is entailed by every context that fits at `s` and entails `P` (`floor_intro`); on what fits at
`s` it is the identity (`floor_of_fits`). In the model it is evaluation at the truncation of the
world below `s` (`floor_holds_sect`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The floor of `P` at `s`: the lift of its representative at `s`. -/
def floor (s : I) (P : IProp I B GF) : IProp I B GF := lift s (repr s P)

variable {s : I} {P Γ : IProp I B GF}

/-- **The floor is evaluation at the truncation** of the world below `s`. -/
theorem floor_holds_sect {w : World I B GF} :
    (floor s P).holds w ↔ ✓ w ∧ P.holds (sect s (proj s w)) := by
  simp only [floor, lift_holds, toPred_repr]
  constructor
  · rintro ⟨hv, h, hh, hP⟩
    exact ⟨hv, P.mono hP (sect_mono_ord hh) (sect_valid (proj_valid hv))⟩
  · rintro ⟨hv, hP⟩
    exact ⟨hv, proj s w, ord_refl _, hP⟩

theorem fits_floor : Fits s (floor s P) := fits_lift s _

theorem floor_elim : floor s P ⊢ P := fun w hw => by
  obtain ⟨hv, hP⟩ := floor_holds_sect.mp hw
  exact P.mono hP (sect_proj_ord s w) hv

/-- The introduction rule: a context that fits at `s` and entails `P` entails its floor. -/
theorem floor_intro (hΓ : Fits s Γ) (h : Γ ⊢ P) : Γ ⊢ floor s P := fun w hw => by
  have hv := Γ.holds_valid hw
  refine floor_holds_sect.mpr ⟨hv, h _ ?_⟩
  exact hΓ _ _ hv (sect_valid (proj_valid hv)) (proj_sect_proj s w).symm hw

theorem floor_of_fits (hP : Fits s P) : floor s P = P := lift_repr hP

end

end NoStepIndex

end
