import NoStepIndex.Model.Tower.HasRank

/-! # The floor of a proposition at a rank

`floor s P := lift s (repr s P)` is the greatest proposition below `P` that fits at `s`
(`docs/two-foundations.md` §2): it fits at `s` (`HasRank.floor`), entails `P` (`floor_elim`),
and is entailed by every context that fits at `s` and entails `P` (`floor_intro`). In the model
it is evaluation at the truncation of the world below `s` (`floor_holds_sect`), and it is the
identity on exactly what fits (`Fits.iff_floor_eq`). -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-- The floor of `P` at `s`: the lift of its representative at `s`. -/
def floor (s : I) (P : IProp I B GF) : IProp I B GF := lift s (repr s P)

variable {s : I} {P Q Γ : IProp I B GF}

theorem floor_holds {w : World I B GF} :
    (floor s P).holds w ↔ ✓ w ∧ ∃ h, h ≼ₒ proj s w ∧ P.holds (sect s h) := by
  simp only [floor, lift_holds, toPred_repr]

/-- **The floor is evaluation at the truncation** of the world below `s`. -/
theorem floor_holds_sect {w : World I B GF} :
    (floor s P).holds w ↔ ✓ w ∧ P.holds (sect s (proj s w)) := by
  rw [floor_holds]
  constructor
  · rintro ⟨hv, h, hh, hP⟩
    exact ⟨hv, P.mono hP (sect_mono_ord hh) (sect_valid (proj_valid hv))⟩
  · rintro ⟨hv, hP⟩
    exact ⟨hv, proj s w, ord_refl _, hP⟩

theorem fits_floor : Fits s (floor s P) := fits_lift s _

instance HasRank.floor : HasRank (floor s P) s := ⟨fits_floor⟩

theorem floor_elim : floor s P ⊢ P := fun w hw => by
  obtain ⟨hv, hP⟩ := floor_holds_sect.mp hw
  exact P.mono hP (sect_proj_ord s w) hv

/-- The introduction rule: a context that fits at `s` and entails `P` entails its floor. -/
theorem floor_intro (hΓ : Fits s Γ) (h : Γ ⊢ P) : Γ ⊢ floor s P := fun w hw => by
  have hv := Γ.holds_valid hw
  have hs : ✓ sect s (proj s w) := sect_valid (proj_valid hv)
  refine floor_holds.mpr ⟨hv, proj s w, ord_refl _, h _ ?_⟩
  exact hΓ _ _ hv hs (proj_sect_proj s w).symm hw

theorem floor_of_fits (hP : Fits s P) : floor s P = P := lift_repr hP

/-- A proposition fits at `s` exactly when it is its own floor at `s`: the propositions that fit
at `s` are the fixed points of the floor. -/
theorem Fits.iff_floor_eq : Fits s P ↔ floor s P = P :=
  ⟨floor_of_fits, fun h => h ▸ fits_floor⟩

theorem floor_mono (h : P ⊢ Q) : floor s P ⊢ floor s Q :=
  floor_intro fits_floor (floor_elim.trans h)

instance floor_persistent [Persistent P] : Persistent (floor s P) where
  persistent w hw := by
    obtain ⟨hv, h, hh, hP⟩ := floor_holds.mp hw
    have hP' := (Pred.persistently_holds.mp (Persistent.persistent (P := P) _ hP)).2
    rw [← sect_core] at hP'
    refine Pred.persistently_holds.mpr ⟨hv, floor_holds.mpr ⟨valid_core hv, core h, ?_, hP'⟩⟩
    rw [proj_core]
    exact core_mono_ord hh

end

end NoStepIndex

end
