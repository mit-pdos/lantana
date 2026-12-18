module

public import NoStepIndex.Model.Tower.Fits

/-! # The floor of a proposition at a rank

`floor r P := lift r (repr r P)`, the proposition `P` read on the world below `r`: the greatest
proposition below `P` that fits at `r` (`fits_floor`, `floor_elim`, `floor_intro`), and the
identity exactly on what fits at `r` (`fits_iff_floor_eq`). It characterises fitting, states limits
(`Examples/Model/Limits/FloorHandle.lean`), and makes an interpretation stratified when each label
is read through the floor at the rank above it
(`Examples/ProgramLogic/Foundations/CallbackDecoder.lean`). No rule of proofs and no other module
of the core uses it: a decoder is asked to fit only below the rank in question (`DecBelow`;
`docs/two-foundations.md` §2, "The floor"). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The floor of `P` at `r`: the lift of its representative at `r`. -/
def floor (r : I) (P : IProp I B GF) : IProp I B GF := lift r (repr r P)

variable {r : I} {P Q Γ : IProp I B GF}

theorem floor_holds_sect {w : World I B GF} :
    (floor r P).holds w ↔ ✓ w ∧ P.holds (sect r (proj r w)) := by
  rw [floor, lift_holds, toPred_repr]

theorem fits_floor : Fits r (floor r P) := fits_lift r _

theorem floor_elim : floor r P ⊢ P := fun w hw => by
  obtain ⟨hv, hP⟩ := floor_holds_sect.mp hw
  exact P.mono hP (sect_proj_ord r w) hv

theorem floor_intro (hΓ : Fits r Γ) (h : Γ ⊢ P) : Γ ⊢ floor r P := fun w hw => by
  have hv := Γ.holds_valid hw
  refine floor_holds_sect.mpr ⟨hv, h _ ?_⟩
  exact hΓ _ _ hv (sect_valid (proj_valid hv)) (proj_sect_proj r w).symm hw

theorem floor_mono (h : P ⊢ Q) : floor r P ⊢ floor r Q :=
  floor_intro fits_floor (floor_elim.trans h)

theorem floor_of_fits (hP : Fits r P) : floor r P = P := lift_repr hP

theorem fits_iff_floor_eq : Fits r P ↔ floor r P = P :=
  ⟨floor_of_fits, fun h => h ▸ fits_floor⟩

end NoStepIndex

end
