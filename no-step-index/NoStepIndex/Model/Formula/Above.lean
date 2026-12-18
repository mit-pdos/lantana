module

public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Inv.FUpdLe

/-! # A level above a level

A level `L'` of a higher rank over the same signatures is above a level `L` at a knowledge `G₀`
of `L` (`Level.Above`) when its formulas of the ranks below `Rank.succ r` read as `L` reads them
at `G₀`. Then `G₀` fits at `Rank.succ r` (`Level.Above.fitsAll`), and the bound and decoder of
`L'` at every knowledge extend those of `L` at `G₀` (`Level.Above.fupdLe`), so a library imports
what holds below as it is (`ProgramLogic/Formula/Import.lean`). `Level.above` builds such a level
from algebras at every knowledge that fits at `Rank.succ r`, as what is known in a theory that
preserves fitting does, and installs each algebra of a family of them (`Level.above_algebraIn`);
`Theory.above` is the level above what a theory knows. The import is
one-way, and within one rank there is none (`Examples/ProgramLogic/Formula/NoSameRankImport.lean`).
See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r r' : I}

open Formula.Notation

/-! ## A level above a level -/

/-- The level `L'` of the rank `r'` is above the level `L` at the knowledge `G₀`: `r < r'`, and
the formulas of the ranks below `Rank.succ r` read as `L` reads them at `G₀`. -/
structure Level.Above (L : Level S A B GF r) (G₀ : Know) (L' : Level S A B GF r') : Prop where
  /-- The rank above is higher. -/
  lt : r < r'
  /-- The formulas of the ranks below `Rank.succ r` read as `L` reads them at `G₀`. -/
  rest_equiv : ∀ s, s < Rank.succ r → ∀ x, L'.rest s x ⊣⊢ L.interp G₀ s x

namespace Level.Above
variable {L : Level S A B GF r} {G₀ : Know} {L' : Level S A B GF r'} (h : L.Above G₀ L')
include h

/-- The knowledge below fits at `Rank.succ r`: an ask of the rank `r` reads above as the
knowledge at its claim, and the reading of the other ranks fits. -/
theorem fitsAll : FitsAll (Rank.succ r) G₀ := fun c =>
  have heq : L'.rest r (Form.ofClaim c) = L.interp G₀ r (Form.ofClaim c) :=
    BI.equiv_iff.2 (h.rest_equiv r (Rank.lt_succ r) (Form.ofClaim c))
  (heq.trans ((L.interp_self G₀ _).trans (L.eval_ofClaim G₀ c))) ▸ L'.fits_rest r _

theorem fits_eval (x : Fm) : Fits r' (L.eval G₀ x) :=
  (L.fits_eval h.fitsAll x).mono (Rank.succ_le_iff.2 h.lt)

/-- The bound and decoder of the level above, at every knowledge, extend those of the level below
at `G₀`. -/
theorem fupdLe [InvIn GF (Form S A)] (G : Claim S A (Carrier B GF r') → IProp I B GF) :
    FUpdLe L.bound (L.dec G₀) L'.bound (L'.dec G) :=
  fupdLe_below_dec (Rank.succ_le_succ_iff.2 (Std.le_of_lt h.lt)) fun s hs x =>
    have hne : s ≠ r' := Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.lt_succ_iff.1 hs) h.lt)
    L'.interp_of_ne G hne x ▸ (h.rest_equiv s hs x).symm

end Level.Above

/-! ## The level above a level -/

section Above
variable (L : Level S A B GF r) (G₀ : Know) (hG₀ : FitsAll (Rank.succ r) G₀)
  (algs : (i : S.Slot) → Algebra S A B GF r' (S.part i))

open Classical in
/-- The level of the rank `r'` above `L` at the knowledge `G₀`, from the algebras `algs`: the
formulas of the ranks below `Rank.succ r` read as `L` reads them at `G₀`, the others by
`defaultRest`. -/
abbrev Level.above : Level S A B GF r' where
  algebra := algs
  rest s x := if s < Rank.succ r then L.interp G₀ s x else defaultRest s x
  fits_rest s x := by
    by_cases hs : s < Rank.succ r
    · exact (ite_eq_left hs).symm ▸ (L.stratified hG₀).fits s x
    · exact (ite_eq_right hs).symm ▸ fits_defaultRest s x
  rest_native s p := by
    by_cases hs : s < Rank.succ r
    · exact (ite_eq_left hs).trans (L.interp_native _ s p)
    · exact ite_eq_right hs

theorem Level.above_rest_of_lt {s : I} (hs : s < Rank.succ r) (x : Form S A (Carrier B GF s)) :
    (L.above G₀ hG₀ algs).rest s x = L.interp G₀ s x :=
  ite_eq_left hs

theorem Level.above_rest_of_not_lt {s : I} (hs : ¬s < Rank.succ r)
    (x : Form S A (Carrier B GF s)) : (L.above G₀ hG₀ algs).rest s x = defaultRest s x :=
  ite_eq_right hs

theorem Level.above_above (hr : r < r') : L.Above G₀ (L.above G₀ hG₀ algs) where
  lt := hr
  rest_equiv _ hs x := .of_eq (L.above_rest_of_lt G₀ hG₀ algs hs x)

variable {L G₀ hG₀ algs} in
/-- The level above from a family of algebras installs each algebra of the family, as the ground
level does (`Level.ground_algebraIn`). -/
instance Level.above_algebraIn {F : Fragment.{max u v}} [FragmentIn F S]
    {alg : Algebra S A B GF r' F} [h : AlgebraOf algs alg] : AlgebraIn (L.above G₀ hG₀ algs) alg :=
  ⟨h.agrees⟩

end Above

/-! ## The level above what a theory knows -/

section TheoryAbove
variable {L : Level S A B GF r} (T : Theory L) [T.PreservesFits]
  (algs : (i : S.Slot) → Algebra S A B GF r' (S.part i))

/-- The level of the rank `r'` above what `T` knows, from the algebras `algs`. -/
abbrev Theory.above : Level S A B GF r' :=
  L.above T.known T.fits_known algs

theorem Theory.above_above (hr : r < r') : L.Above T.known (T.above algs) :=
  L.above_above T.known T.fits_known algs hr

end TheoryAbove

end Formula
end NoStepIndex

end
