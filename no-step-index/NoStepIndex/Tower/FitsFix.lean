import NoStepIndex.Tower.Fits
import NoStepIndex.Fixpoint.BIFix
import NoStepIndex.Fixpoint.Linking

/-! # Fixed points stay at their rank

The least and greatest fixed points of a monotone operator on families of propositions
(`NoStepIndex/Fixpoint/BIFix.lean`) quantify over *all* candidate families, so the closure of
`Fits` under quantifiers (`Fits.forall`, `Fits.exists`) does not apply to them directly. They
still fit at a rank `r` whenever the operator preserves fitting at `r` (`fits_lfp`, `fits_gfp`).

The proof replaces each candidate by a fitting one. The *fibre closure* `fibreClosure r P` holds
at `w` when `P` holds at some valid world with the same projection below `r` as `w`; it is the
least proposition above `P` that fits at `r`, and it is upward closed by gluing the projection of
the larger world onto the witness (`glue`). Dually the *fibre interior* `fibreInterior r P`, which
holds at `w` when `P` holds on the whole fibre of `w`, is the greatest fitting proposition below
`P`. The closure of a post-fixed point is a post-fixed point, and the interior of a pre-fixed
point is a pre-fixed point.

The operators of the program logic preserve fitting only on some indices (a weakest
precondition fits at `r` only for masks below `r` and postconditions that fit at `r`), so the
lemmas are stated relative to a set `G` of good indices (`fits_lfp_of`, `fits_gfp_of`): the
candidate is closed (or restricted) at the good indices only. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA

universe u

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-! ## The fibre closure and the fibre interior -/

/-- The fibre closure of `P` at `r`: `P` holds at some valid world with the same projection below
`r`. -/
def fibreClosure (r : I) (P : IProp I B U) : IProp I B U where
  holds w := ✓ w ∧ ∃ w', ✓ w' ∧ proj r w' = proj r w ∧ P.holds w'
  holds_valid h := h.1
  mono := by
    rintro w v ⟨-, w', hw', e, hP⟩ hwv hv
    refine ⟨hv, glue r (proj r v) w', glue_valid (proj_valid hv) hw', proj_glue r _ w', ?_⟩
    refine P.mono hP ?_ (glue_valid (proj_valid hv) hw')
    have := glue_mono_ord (r := r) (e ▸ proj_mono_ord hwv) (ord_refl w')
    rwa [glue_proj] at this

/-- The fibre interior of `P` at `r`: `P` holds at every valid world with the same projection
below `r`. -/
def fibreInterior (r : I) (P : IProp I B U) : IProp I B U where
  holds w := ✓ w ∧ ∀ w', ✓ w' → proj r w' = proj r w → P.holds w'
  holds_valid h := h.1
  mono := by
    rintro w v ⟨hw, h⟩ hwv hv
    refine ⟨hv, fun v' hv' e => ?_⟩
    have hu : ✓ glue r (proj r w) v' := glue_valid (proj_valid hw) hv'
    refine P.mono (h _ hu (proj_glue r _ v')) ?_ hv'
    have := glue_mono_ord (r := r) (e ▸ proj_mono_ord hwv) (ord_refl v')
    rwa [glue_proj] at this

variable {r : I} {P Q : IProp I B U}

/-- The fibre closure fits. -/
theorem fits_fibreClosure (r : I) (P : IProp I B U) : Fits r (fibreClosure r P) :=
  fun _ _ _ hw' e ⟨_, w'', hw'', e', hP⟩ => ⟨hw', w'', hw'', e'.trans e, hP⟩

/-- The fibre closure is above the proposition. -/
theorem le_fibreClosure (r : I) (P : IProp I B U) : P ⊢ fibreClosure r P :=
  fun w hP => ⟨P.holds_valid hP, w, P.holds_valid hP, rfl, hP⟩

/-- The fibre closure is below every fitting proposition above the proposition. -/
theorem fibreClosure_le (hQ : Fits r Q) (h : P ⊢ Q) : fibreClosure r P ⊢ Q :=
  fun w ⟨hw, w', hw', e, hP⟩ => hQ w' w hw' hw e (h w' hP)

/-- The fibre interior fits. -/
theorem fits_fibreInterior (r : I) (P : IProp I B U) : Fits r (fibreInterior r P) :=
  fun _ _ _ hw' e ⟨_, h⟩ => ⟨hw', fun w'' hw'' e' => h w'' hw'' (e'.trans e.symm)⟩

/-- The fibre interior is below the proposition. -/
theorem fibreInterior_le (r : I) (P : IProp I B U) : fibreInterior r P ⊢ P :=
  fun w ⟨hw, h⟩ => h w hw rfl

/-- The fibre interior is above every fitting proposition below the proposition. -/
theorem le_fibreInterior (hQ : Fits r Q) (h : Q ⊢ P) : Q ⊢ fibreInterior r P :=
  fun w hQw => ⟨Q.holds_valid hQw, fun w' hw' e =>
    h w' (hQ w w' (Q.holds_valid hQw) hw' e.symm hQw)⟩

/-! ## Fixed points -/

variable {A : Type _} {F : (A → IProp I B U) → (A → IProp I B U)}

open Classical in
/-- The greatest fixed point fits at `r` at every good index, if the operator preserves fitting
at `r` on the good indices. -/
theorem fits_gfp_of (G : A → Prop) (hmono : Mono F)
    (hF : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (F X a)) {a : A}
    (ha : G a) : Fits r (gfp F a) := by
  intro w w' hw hw' e h
  obtain ⟨X, hX, hXa⟩ := Pred.exists_holds.mp h
  have hpost : ∀ a, X a ⊢ F X a := (Pred.pure_holds.mp hX).1
  let X' : A → IProp I B U := fun a => if G a then fibreClosure r (X a) else X a
  have hXX' : ∀ a, X a ⊢ X' a := fun a => by
    by_cases hG : G a
    · simp only [X', hG]; exact le_fibreClosure r _
    · simp only [X', hG]; exact .rfl
  have hfit : ∀ a, G a → Fits r (X' a) := fun a hG => by
    simp only [X', hG]; exact fits_fibreClosure r _
  have hpost' : ∀ a, X' a ⊢ F X' a := fun a => by
    by_cases hG : G a
    · simp only [X', hG]
      exact fibreClosure_le (hF X' hfit a hG) ((hpost a).trans (hmono hXX' a))
    · simp only [X', hG]
      exact (hpost a).trans (hmono hXX' a)
  have hX'a : (X' a).holds w' := hfit a ha w w' hw hw' e (hXX' a w hXa)
  exact gfp_coind hpost' a w' hX'a

open Classical in
/-- The least fixed point fits at `r` at every good index, if the operator preserves fitting at
`r` on the good indices. -/
theorem fits_lfp_of (G : A → Prop) (hmono : Mono F)
    (hF : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (F X a)) {a : A}
    (ha : G a) : Fits r (lfp F a) := by
  intro w w' hw hw' e h
  refine Pred.forall_holds.mpr ⟨hw', fun X => Pred.imp_holds.mpr ⟨hw', fun y hy hφ => ?_⟩⟩
  have hpre : ∀ a, F X a ⊢ X a := (Pred.pure_holds.mp hφ).1
  let X' : A → IProp I B U := fun a => if G a then fibreInterior r (X a) else X a
  have hX'X : ∀ a, X' a ⊢ X a := fun a => by
    by_cases hG : G a
    · simp only [X', hG]; exact fibreInterior_le r _
    · simp only [X', hG]; exact .rfl
  have hfit : ∀ a, G a → Fits r (X' a) := fun a hG => by
    simp only [X', hG]; exact fits_fibreInterior r _
  have hpre' : ∀ a, F X' a ⊢ X' a := fun a => by
    by_cases hG : G a
    · simp only [X', hG]
      exact le_fibreInterior (hF X' hfit a hG) ((hmono hX'X a).trans (hpre a))
    · simp only [X', hG]
      exact (hmono hX'X a).trans (hpre a)
  have hX'a : (X' a).holds w := lfp_ind hpre' a w h
  have hXa : (X a).holds w' := hX'X a w' (hfit a ha w w' hw hw' e hX'a)
  exact (X a).mono hXa hy (Pred.pure_holds.mp hφ).2

/-- The greatest fixed point of an operator that preserves fitting at `r` fits at `r`. -/
theorem fits_gfp (hmono : Mono F) (hF : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a))
    (a : A) : Fits r (gfp F a) :=
  fits_gfp_of (fun _ => True) hmono (fun X hX a _ => hF X (fun a => hX a trivial) a) trivial

/-- The least fixed point of an operator that preserves fitting at `r` fits at `r`. -/
theorem fits_lfp (hmono : Mono F) (hF : ∀ X, (∀ a, Fits r (X a)) → ∀ a, Fits r (F X a))
    (a : A) : Fits r (lfp F a) :=
  fits_lfp_of (fun _ => True) hmono (fun X hX a _ => hF X (fun a => hX a trivial) a) trivial

/-- The mixed fixed point (`Fixpoint/Linking.lean`: inductive in the step operator `Fs`,
coinductive in the operator `Cn` of named points) fits at `r` at every good index, if both
operators preserve fitting at `r` on the good indices. -/
theorem fits_mixedFix_of {Fs Cn : (A → IProp I B U) → (A → IProp I B U)} (G : A → Prop)
    (hFm : Mono Fs) (hCm : Mono Cn)
    (hF : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (Fs X a))
    (hC : ∀ X, (∀ a, G a → Fits r (X a)) → ∀ a, G a → Fits r (Cn X a)) {a : A}
    (ha : G a) : Fits r (mixedFix Fs Cn a) :=
  fits_gfp_of G (mixedFix_mono hFm hCm)
    (fun W hW _ ha => fits_lfp_of (F := fun V a => iprop(Fs V a ∨ Cn W a)) G
      (fun _ _ h a => or_mono (hFm h a) .rfl)
      (fun V hV a ha => (hF V hV a ha).or (hC W hW a ha)) ha) ha

end

end NoStepIndex

end
