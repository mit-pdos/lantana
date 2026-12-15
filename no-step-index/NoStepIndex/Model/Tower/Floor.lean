import NoStepIndex.Model.Tower.Fits

/-! # The floor of a proposition at a rank

`floor s P := lift s (repr s P)` is the proposition `P` read on the part of the world below `s`:
in the model it is evaluation at the truncation of the world below `s` (`floor_holds_sect`). Its
universal property (`docs/two-foundations.md` §2): it is the largest proposition below `P` that
fits at `s`. It fits at `s` (`fits_floor`), entails `P` (`floor_elim`), and is entailed by every
context that fits at `s` and entails `P` (`floor_intro`); so it is monotone (`floor_mono`). On
what fits at `s` it is the identity, and the propositions that fit at `s` are exactly its fixed
points (`floor_of_fits`, `Fits.iff_floor_eq`).

The floor is a notion of the model, not an operation that proofs work with: on a proposition that
fits it is the identity, and on one that does not it weakens it, possibly to `False`. So a
decoder is not asked to floor what it reads, only to fit below the rank in question (`DecBelow`,
`Model/InvTower/Below.lean`). The floor serves:
* the limits, stated sharply: the floor at `r` of a proposition that owns a tag of a name of rank
  `r` is `False` (`floor_of_entails_exists_tag`, `Model/InvTower/Below.lean`), in particular the
  floor at `r` of the handle of an invariant at a label of rank `r` (`floor_invAt`,
  `Model/InvTower/Invariants.lean`);
* the characterisation of fitting (`Fits.iff_floor_eq`);
* the comparison of decoders: at rank `0`, a decoder that reads the knowledge floored at the rank
  above the name knows the same tasks as the decoder that reads it as it is
  (`Examples/ProgramLogic/Foundations/CallbackDecoder.lean`). -/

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

theorem floor_mono (h : P ⊢ Q) : floor s P ⊢ floor s Q :=
  floor_intro fits_floor (floor_elim.trans h)

theorem floor_of_fits (hP : Fits s P) : floor s P = P := lift_repr hP

/-- A proposition fits at `s` exactly when it is its own floor at `s`: the propositions that fit
at `s` are the fixed points of the floor. -/
theorem Fits.iff_floor_eq : Fits s P ↔ floor s P = P :=
  ⟨floor_of_fits, fun h => h ▸ fits_floor⟩

end

end NoStepIndex

end
