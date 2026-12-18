module

public import NoStepIndex.Model.Inv.Fits
public import NoStepIndex.Model.Tower.FitsFix
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre

/-! # What of a weakest precondition fits under a rank

The counterpart of `Model/Inv/Fits.lean` for the weakest preconditions. Those under the bound
`.rank b`, at a decoder that fits below `b` (`DecBelow`), fit at `b` at every mask, as the masked
updates under `.rank b` do (`fits_fupd_of_le`, `Model/Inv/Fits.lean`): they can be stored in an
invariant at `b` or above, and are used under every larger bound (`gwp_mono_bound`,
`pwp_mono_bound`, `twp_mono_bound`, `ProgramLogic/WeakestPre/Simulation.lean`). The lemmas of
fitting are at every rank `m` from `b` up, as a postcondition or the program parameters may fit
only above `b`. A call specification
preserves fitting at `b` (`CallSpec.PreservesFits`) when, for a family that fits, its calls whose
postcondition fits at `b` fit; the step functional and one step against such a call specification
preserve the families that fit (`fits_wpPre`, `fits_wpStep`). The total weakest precondition is a
least fixed point and so fits (`fits_twp`); at the empty hypothesis `pwp` is the greatest fixed
point of its step and so fits (`fits_pwp`); at another hypothesis its closure quantifies over
intermediate postconditions, which need not fit. Rank inference (`HasRank.pwp`, `HasRank.twp`)
gives a weakest precondition under `.rank b` the maximum of `b`, of the rank of the program
parameters (`ProgramRank`) and of the rank of its postcondition. Under the top a masked update fits
at no rank (`not_fits_fupd_top`, `Model/Inv/Limits.lean`): what is stored is stated under a
rank. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  {d : Label I B GF U → IProp I B GF} {b m r s t t' : I}
  {E : NSet Name} {e : Expr} {Φ : Val → IProp I B GF}
  {J J' : CallSpec (IProp I B GF) Expr Val}

/-! ## Configurations whose postcondition fits -/

/-- The postcondition of the configuration `a` fits at `b`. A mask has no rank, and the expression
none either, so this is all that a configuration needs to fit at `b`. -/
def PostFits (b : I) (a : Conf (IProp I B GF) Expr Val) : Prop :=
  ∀ v, Fits b (a.2.2 v)

/-- The family `W` fits at `b` at every configuration whose postcondition fits at `b`. -/
def FitsConf (b : I) (W : Conf (IProp I B GF) Expr Val → IProp I B GF) : Prop :=
  ∀ a, PostFits b a → Fits b (W a)

/-! ## Call specifications that preserve fitting -/

/-- The call specification `J` preserves fitting at `b`: for a family that fits at `b`, a call
whose postcondition fits at `b` fits at `b`. -/
class CallSpec.PreservesFits (J : CallSpec (IProp I B GF) Expr Val) (b : I) : Prop where
  /-- The specification preserves fitting at `b`. -/
  fits : ∀ W : Conf (IProp I B GF) Expr Val → IProp I B GF, FitsConf b W →
    ∀ E e Q, PostFits b (E, e, Q) → Fits b (J.spec W E e Q)

/-- The empty call specification preserves fitting at every rank. -/
instance CallSpec.PreservesFits.empty (b : I) :
    (∅ : CallSpec (IProp I B GF) Expr Val).PreservesFits b where
  fits _ _ _ _ _ _ := fits_false b

/-- The union of two call specifications that preserve fitting at `b` preserves it. -/
instance CallSpec.PreservesFits.union [hJ : J.PreservesFits b] [hJ' : J'.PreservesFits b] :
    (J ∪ J').PreservesFits b where
  fits W hW E e Q ha := (hJ.fits W hW E e Q ha).or (hJ'.fits W hW E e Q ha)

theorem fits_call (hJ : J.PreservesFits b)
    (W : Conf (IProp I B GF) Expr Val → IProp I B GF) (hW : FitsConf b W) :
    FitsConf b (J.call W) := by
  rintro ⟨E, e, Φ⟩ ha
  rw [CallSpec.call_eq]
  exact Fits.exists fun ctx => Fits.exists fun e' => (fits_pure _ _).sep
    (hJ.fits W hW E e' _ fun v => hW _ ha)

variable [ProgramG (IProp I B GF) State Val]

/-! ## Program parameters at a rank -/

/-- The program parameters, the state interpretation and the postcondition of forked threads, fit at
rank `s`, found by instance search. -/
class ProgramRank (I : Type u) [Rank I] (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (State Val : Type _)
    [ProgramG (IProp I B GF) State Val] (s : outParam I) : Prop where
  /-- The state interpretation fits at `s`. -/
  fits_stateInterp : ∀ σ : State, Fits s (stateInterp (PROP := IProp I B GF) σ)
  /-- The postcondition of forked threads fits at `s`. -/
  fits_forkPost : ∀ v : Val, Fits s (forkPost (PROP := IProp I B GF) v)

theorem ProgramRank.mono (hP : ProgramRank I B GF State Val s) (h : s ≤ t) :
    ProgramRank I B GF State Val t :=
  ⟨fun σ => (hP.fits_stateInterp σ).mono h, fun v => (hP.fits_forkPost v).mono h⟩

/-! ## Weakest preconditions -/

/-- The step functional under `.rank b`, at a decoder that fits below `b`, preserves the families
that fit at a rank `m` from `b` up and above zero; the masked updates fit at every mask. -/
theorem fits_wpPre [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : ProgramRank I B GF State Val m)
    (W : Conf (IProp I B GF) Expr Val → IProp I B GF) (hW : FitsConf m W) :
    FitsConf m (wpPre (.rank b) d W) := by
  rintro ⟨E, e, Φ⟩ hΦ
  cases h : toVal e with
  | some v =>
    rw [wpPre_of_toVal_some h]
    exact fits_fupd_of_le hbm hm (hΦ v)
  | none =>
    rw [wpPre_of_toVal_none h]
    refine Fits.forall fun σ => (hP.fits_stateInterp σ).wand (fits_fupd_of_le hbm hm
      ((fits_pure _ _).sep (Fits.forall fun obs => Fits.forall fun e₂ =>
        Fits.forall fun σ₂ => Fits.forall fun efs => (fits_pure _ _).wand
          (fits_fupd_of_le hbm hm
            ((hP.fits_stateInterp σ₂).sep ((hW (E, e₂, Φ) hΦ).sep
              (Fits.bigSepL fun _ ef => hW (NSet.univ, ef, forkPost) hP.fits_forkPost)))))))

/-- A total weakest precondition under `.rank b`, at a decoder that fits below `b`, fits at every
rank `m` from `b` up and above zero at which its parts fit: it is a least fixed point. -/
theorem fits_twp [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : ProgramRank I B GF State Val m) (hΦ : PostFits m (E, e, Φ)) :
    Fits m (twp (.rank b) d E e Φ) :=
  fits_lfp_on (PostFits m) wpPre_monotone (fits_wpPre hbm hm hP) hΦ

theorem fits_wpStep [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : ProgramRank I B GF State Val m) (hJ : J.PreservesFits m)
    (W : Conf (IProp I B GF) Expr Val → IProp I B GF) (hW : FitsConf m W) :
    FitsConf m (wpStep (.rank b) d J W) := by
  rintro ⟨E, e, Φ⟩ hΦ
  exact fits_fupd_of_le hbm hm
    ((fits_wpPre hbm hm hP W hW _ hΦ).or (fits_call hJ W hW _ hΦ))

/-- A weakest precondition at the empty hypothesis under `.rank b`, at a decoder that fits below
`b`, fits at every rank `m` from `b` up and above zero at which its parts fit: there it is the
greatest fixed point of its step. -/
theorem fits_pwp [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : ProgramRank I B GF State Val m) (hJ : J.PreservesFits m) (hΦ : PostFits m (E, e, Φ)) :
    Fits m (pwp (.rank b) d J ⊥ E e Φ) := by
  change Fits m (pwpConf (.rank b) d J ⊥ (E, e, Φ))
  rw [pwp_eq_gfp]
  exact fits_gfp_on (PostFits m) wpStep_monotone (fits_wpStep hbm hm hP hJ) hΦ

/-! ## Rank inference for weakest preconditions -/

namespace HasRank

/-- Rank inference for a weakest precondition at the empty hypothesis under `.rank b`, at any mask,
against a call specification that preserves fitting at the rank found. -/
instance pwp [DecBelow d b] [hP : ProgramRank I B GF State Val s] [∀ v, HasRank (Φ v) r]
    [h : RankLe (Rank.succ Rank.zero) b] [e₁ : RankEq (max s r) t'] [e₂ : RankEq (max b t') t]
    [J.PreservesFits t] :
    HasRank (NoStepIndex.pwp (.rank b) d J ⊥ E e Φ) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e₂
  have hb : b ≤ max b (max s r) := Std.left_le_max
  have hs : s ≤ max b (max s r) := Std.le_trans Std.left_le_max Std.right_le_max
  have hr : r ≤ max b (max s r) := Std.le_trans Std.right_le_max Std.right_le_max
  exact ⟨fits_pwp hb (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) hb)
    (hP.mono hs) ‹_› fun v => fits_of_le hr⟩

/-- Rank inference for a total weakest precondition under `.rank b`, at any mask. -/
instance twp [DecBelow d b] [hP : ProgramRank I B GF State Val s] [∀ v, HasRank (Φ v) r]
    [h : RankLe (Rank.succ Rank.zero) b] [e₁ : RankEq (max s r) t'] [e₂ : RankEq (max b t') t] :
    HasRank (NoStepIndex.twp (.rank b) d E e Φ) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e₂
  have hb : b ≤ max b (max s r) := Std.left_le_max
  have hs : s ≤ max b (max s r) := Std.le_trans Std.left_le_max Std.right_le_max
  have hr : r ≤ max b (max s r) := Std.le_trans Std.right_le_max Std.right_le_max
  exact ⟨fits_twp hb (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) hb)
    (hP.mono hs) fun v => fits_of_le hr⟩

end HasRank

end NoStepIndex

end
