import NoStepIndex.Model.Formula.Syntax
import NoStepIndex.Model.InvTower.FUpdLe

/-! # A level above a level

A level `L'` of a higher rank over the same signatures is above a level `L` at a knowledge `K₀`
of `L` (`Level.Above`) when its formulas of the ranks below `Rank.succ r` read as `L` reads them
at `K₀`. Then `K₀` fits at `Rank.succ r`, and every world of `L'` extends the world of `L` at
`K₀` (`Level.Above.fupdLe`), so a library imports what holds below as it is
(`ProgramLogic/Formula/Import.lean`). `Level.above` builds such a level from algebras at every
knowledge that fits at `Rank.succ r`, as what is known in a supported theory does. The mask map
above (`MaskMap.above`) reads a code as the names read below and those of the ranks from
`Rank.succ r` to the rank above; `MaskMap.Le` is what an import asks of two mask maps. The import
is one-way, and within one rank there is none
(`Examples/ProgramLogic/Formula/NoSameRankImport.lean`). See `docs/two-foundations.md` §5. -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v m

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r r' : I}

open Formula.Notation

/-! ## A level above a level -/

/-- The level `L'` of the rank `r'` is above the level `L` at the knowledge `K₀`: `r < r'`, and
the formulas of the ranks below `Rank.succ r` read as `L` reads them at `K₀`. -/
structure Level.Above (L : Level S A B GF r) (K₀ : Know) (L' : Level S A B GF r') : Prop where
  /-- The rank above is higher. -/
  lt : r < r'
  /-- The formulas of the ranks below `Rank.succ r` read as `L` reads them at `K₀`. -/
  rest_equiv : ∀ s, s < Rank.succ r → ∀ u, L'.rest s u ⊣⊢ L.interp K₀ s u

namespace Level.Above
variable {L : Level S A B GF r} {K₀ : Know} {L' : Level S A B GF r'} (h : L.Above K₀ L')
include h

/-- The knowledge below fits at `Rank.succ r`: an ask of the rank `r` reads above as the
knowledge at its claim, and the reading of the other ranks fits. -/
theorem fitsAll : FitsAll (Rank.succ r) K₀ := fun k =>
  have e : L'.rest r (Form.ofClaim k) = L.interp K₀ r (Form.ofClaim k) :=
    BI.equiv_iff.2 (h.rest_equiv r (Rank.lt_succ r) (Form.ofClaim k))
  (e.trans ((L.interp_self K₀ _).trans (L.eval_ofClaim K₀ k))) ▸ L'.fits_rest r _

theorem fits_eval (p : Fm) : Fits r' (L.eval K₀ p) :=
  (L.fits_eval h.fitsAll p).mono (Rank.succ_le_iff.2 h.lt)

/-- Every world of the level above extends the world of the level below at `K₀`. -/
theorem fupdLe [InvIn GF (Form S A)] (G : Claim S A (Carrier B GF r') → IProp I B GF) :
    FUpdLe L.domain (L.dec K₀) L'.domain (L'.dec G) :=
  fupdLe_below_dec (Rank.succ_le_succ_iff.2 (Std.le_of_lt h.lt)) fun s hs u =>
    have hne : s ≠ r' := Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.lt_succ_iff.1 hs) h.lt)
    L'.interp_of_ne G hne u ▸ (h.rest_equiv s hs u).symm

end Level.Above

/-! ## The level above a level -/

section Above
variable (L : Level S A B GF r) (K₀ : Know) (hK₀ : FitsAll (Rank.succ r) K₀)
  (H : (i : S.Slot) → Algebra S A B GF r' (S.part i))

open Classical in
/-- The level of the rank `r'` above `L` at the knowledge `K₀`, from the algebras `H`: the formulas
of the ranks below `Rank.succ r` read as `L` reads them at `K₀`, the others by `defaultRest`. -/
abbrev Level.above : Level S A B GF r' where
  algebra := H
  rest s u := if s < Rank.succ r then L.interp K₀ s u else defaultRest s u
  fits_rest s u := by
    by_cases hs : s < Rank.succ r
    · exact (ite_eq_left hs).symm ▸ (L.stratified hK₀).fits s u
    · exact (ite_eq_right hs).symm ▸ fits_defaultRest s u
  rest_native s p := by
    by_cases hs : s < Rank.succ r
    · exact (ite_eq_left hs).trans (L.interp_native _ s p)
    · exact ite_eq_right hs

theorem Level.above_rest_of_lt {s : I} (hs : s < Rank.succ r) (u : Form S A (Carrier B GF s)) :
    (L.above K₀ hK₀ H).rest s u = L.interp K₀ s u :=
  ite_eq_left hs

theorem Level.above_rest_of_not_lt {s : I} (hs : ¬s < Rank.succ r)
    (u : Form S A (Carrier B GF s)) : (L.above K₀ hK₀ H).rest s u = defaultRest s u :=
  ite_eq_right hs

theorem Level.above_above (hr : r < r') : L.Above K₀ (L.above K₀ hK₀ H) where
  lt := hr
  rest_equiv _ hs u := .of_eq (L.above_rest_of_lt K₀ hK₀ H hs u)

end Above

/-! ## The masks above -/

section Masks
variable {M : Type m}

/-- Every mask code reads under `masks'` as a larger set of names than under `masks`. -/
def MaskMap.Le (masks : MaskMap r M) (masks' : MaskMap r' M) : Prop :=
  ∀ E, NSet.Subset (masks.read E) (masks'.read E)

variable (masks : MaskMap r M) (hr : r < r')

/-- The mask map of the rank `r'` above `masks`: a code reads as the names that `masks` reads and
those of the ranks from `Rank.succ r` to `r'`. So no code reads above as a mask that leaves out
the names of such a rank. -/
abbrev MaskMap.above : MaskMap r' M where
  read E := NSet.union (masks.read E) (NSet.diff (below (Rank.succ r')) (below (Rank.succ r)))
  subset E k hk := hk.elim
    (fun hk => below_mono (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) k (masks.subset E k hk))
    (fun hk => hk.1)

theorem MaskMap.le_above : masks.Le (masks.above hr) := fun _ =>
  NSet.subset_union_left _ _

/-- A code that reads below as every name below `Rank.succ r` reads above as every name below
`Rank.succ r'`. -/
theorem MaskMap.above_read_eq {E : M} (hE : masks.read E = below (Rank.succ r)) :
    (masks.above hr).read E = below (Rank.succ r') := by
  show NSet.union (masks.read E) (NSet.diff (below (Rank.succ r')) (below (Rank.succ r))) =
    below (Rank.succ r')
  rw [hE]
  funext k
  apply propext
  constructor
  · intro hk
    exact hk.elim (fun hk => below_mono (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) k hk)
      (fun hk => hk.1)
  · intro hk
    by_cases hb : below (Rank.succ r) k
    · exact Or.inl hb
    · exact Or.inr ⟨hk, hb⟩

end Masks

end Formula
end NoStepIndex

end
