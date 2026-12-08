/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Tower.HasRank

/-! # The floor of a proposition at a rank

`floor s P := lift s (repr s P)` is the greatest proposition below `P` that fits at `s`: it fits
at `s` (`HasRank.floor`), entails `P` (`floor_elim`), and is entailed by every context that fits
at `s` and entails `P` (`floor_intro`). A proposition that fits at no rank, such as one that
quantifies over all propositions, is stored at rank `s` as its floor. See
`docs/trace-without-step-indexing.md`, §3. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- The floor of `P` at `s`: the lift of its representative at `s`. -/
def floor (s : I) (P : IProp I B U) : IProp I B U := lift s (repr s P)

variable {s t : I} {P Q Γ : IProp I B U}

theorem floor_holds {w : World I B U} :
    (floor s P).holds w ↔ ✓ w ∧ ∃ h, h ≼ₒ proj s w ∧ P.holds (sect s h) := by
  simp only [floor, lift_holds, toPred_repr]

theorem fits_floor : Fits s (floor s P) := fits_lift s _

instance HasRank.floor : HasRank (floor s P) s := ⟨fits_floor⟩

theorem sect_proj_ord (s : I) (w : World I B U) : sect s (proj s w) ≼ₒ w := by
  have h := glue_mono_ord (r := s) (ord_refl (proj s w)) (World.unit_ord w)
  rwa [glue_proj] at h

theorem floor_elim : floor s P ⊢ P := fun w hw => by
  obtain ⟨hv, h, hh, hP⟩ := floor_holds.mp hw
  exact P.mono hP (ord_trans (sect_mono_ord hh) (sect_proj_ord s w)) hv

/-- The introduction rule: a context that fits at `s` and entails `P` entails its floor. -/
theorem floor_intro (hΓ : Fits s Γ) (h : Γ ⊢ P) : Γ ⊢ floor s P := fun w hw => by
  have hv := Γ.holds_valid hw
  have hs : ✓ sect s (proj s w) := sect_valid (proj_valid hv)
  refine floor_holds.mpr ⟨hv, proj s w, ord_refl _, h _ ?_⟩
  exact hΓ _ _ hv hs (proj_sect_proj s w).symm hw

theorem floor_of_fits (hP : Fits s P) : floor s P = P := lift_repr hP

theorem floor_mono (h : P ⊢ Q) : floor s P ⊢ floor s Q :=
  floor_intro fits_floor (floor_elim.trans h)

theorem floor_le (h : s ≤ t) : floor s P ⊢ floor t P :=
  floor_intro (fits_floor.mono h) floor_elim

instance floor_persistent [Persistent P] : Persistent (floor s P) where
  persistent w hw := by
    obtain ⟨hv, h, hh, hP⟩ := floor_holds.mp hw
    have hP' := (Pred.persistently_holds.mp (Persistent.persistent (P := P) _ hP)).2
    rw [← sect_core] at hP'
    refine Pred.persistently_holds.mpr ⟨hv, floor_holds.mpr ⟨valid_core hv, core h, ?_, hP'⟩⟩
    rw [proj_core]
    exact core_mono_ord hh

end NoStepIndex

end
