module

public import NoStepIndex.Model.Tower.Fits

/-! # The floor of a proposition at a rank

`floor s P := lift s (repr s P)`, the proposition `P` read on the world below `s`: the largest
proposition below `P` that fits at `s` (`fits_floor`, `floor_elim`, `floor_intro`), and the
identity exactly on what fits at `s` (`Fits.iff_floor_eq`). It is a notion of the model, which
characterises fitting and states limits, not an operation of proofs
(`docs/two-foundations.md` §2, "The floor"). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The floor of `P` at `s`: the lift of its representative at `s`. -/
def floor (s : I) (P : IProp I B GF) : IProp I B GF := lift s (repr s P)

variable {s : I} {P Q Γ : IProp I B GF}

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

theorem floor_intro (hΓ : Fits s Γ) (h : Γ ⊢ P) : Γ ⊢ floor s P := fun w hw => by
  have hv := Γ.holds_valid hw
  refine floor_holds_sect.mpr ⟨hv, h _ ?_⟩
  exact hΓ _ _ hv (sect_valid (proj_valid hv)) (proj_sect_proj s w).symm hw

theorem floor_mono (h : P ⊢ Q) : floor s P ⊢ floor s Q :=
  floor_intro fits_floor (floor_elim.trans h)

theorem floor_of_fits (hP : Fits s P) : floor s P = P := lift_repr hP

theorem Fits.iff_floor_eq : Fits s P ↔ floor s P = P :=
  ⟨floor_of_fits, fun h => h ▸ fits_floor⟩

end NoStepIndex

end

end
