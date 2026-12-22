import CallStudy.Feedback

/-! A common interaction gives the compatibility premise by currying.
This includes a WP in the decoder chosen by one family itself. -/

noncomputable section
namespace NoStepIndex.CallStudy.Interaction
open Iris BI Iris.ProofMode Iris.ProgramLogic
open Feedback
open Ordinals (Ordinal)

section Logic

variable {I J D PROP : Type _} [BI PROP] (W : D → I → J → PROP)

abbrev left (w : D) (Y : J → PROP) (i : I) : PROP := iprop(∀ j, Y j -∗ W w i j)
abbrev right (w : D) (X : I → PROP) (j : J) : PROP := iprop(∀ i, X i -∗ W w i j)

/-- The residuals of one interaction. W can contain a restored context
as a further wand premise. No order law on W is needed. -/
theorem polarity (w : D) (X : I → PROP) (Y : J → PROP) :
    X ≤ left W w Y ↔ Y ≤ right W w X := by
  constructor
  · intro h j
    exact forall_intro fun i => wand_intro_left (wand_elim ((h i).trans (forall_elim j)))
  · intro h i
    exact forall_intro fun j => wand_intro_left (wand_elim ((h j).trans (forall_elim i)))

theorem compatible : Compatible (left W) (right W) :=
  fun w X Y => (polarity W w X Y).mpr

end Logic

section Ranked

variable {I J : Type _} {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {b : Ordinal.{0}} {D : Type _} (W : D → I → J → iProp B GF)
  (read : (I → iProp B GF) → D) {p : I → iProp B GF}

/-- The right side is determined last. The same decoder and the same W
are used on both sides of the resulting equations. -/
theorem ranked (hp : FitsAll b p)
    (hw : ∀ X, FitsAll b X → ∀ i j, Fits b (W (read X) i j)) :
    ∃ X Y, p ≤ X ∧ FitsAll b X ∧ FitsAll b Y ∧
      Joint (fun X _ => read X) (left W) (right W) X Y := by
  have rfit (X) (hx : FitsAll b X) : FitsAll b (right W (read X) X) :=
    fun j => Fits.forall fun i => (hx i).wand (hw X hx i j)
  have lfit : FitsAll b (limit p (round read (left W) (right W))) :=
    fits_limit hp fun X hx i => Fits.forall fun j => (rfit X hx j).wand (hw X hx i j)
  have pair := polarized p read (compatible W)
  exact ⟨_, _, pair.1, lfit, rfit _ lfit, pair.2⟩

variable {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  (d : (I → iProp B GF) → Label Ordinal.{0} B GF U → iProp B GF)
  (restored : I → J → iProp B GF) (code : I → J → Expr) (post : I → J → Val → iProp B GF)

abbrev run (b : Ordinal.{0}) (w : Label Ordinal.{0} B GF U → iProp B GF) (i : I) (j : J) :=
  iprop(restored i j -∗ pwp (.rank b) w ∅ ⊥ ⊤ (code i j) (post i j))

theorem exact_wp (hp : FitsAll b p) (pos : Rank.zero < b) (hr : ProgramRank B GF State Val b)
    (hd : ∀ X, FitsAll b X → DecBelow (d X) b)
    (hR : ∀ i j, Fits b (restored i j)) (hQ : ∀ i j v, Fits b (post i j v)) :
    ∃ X Y, p ≤ X ∧ FitsAll b X ∧ FitsAll b Y ∧
      Joint (fun X _ => d X) (left (run restored code post b))
        (right (run restored code post b)) X Y := by
  apply ranked _ _ hp
  intro X hX i j
  haveI := hd X hX
  exact (hR i j).wand (fits_pwp (Std.le_refl _) pos hr inferInstance (hQ i j))

end Ranked

end NoStepIndex.CallStudy.Interaction
