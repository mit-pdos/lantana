/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.RecordFits
public import Lantana.ProgramLogic.WeakestPre.WeakestPre

/-! # What of a weakest precondition fits under a rank

The weakest precondition under the bound `.rank b`, at a decoder that fits below `b`, fits at
every thread and mask and at every rank `m` above zero, from `b` up, at which its program
parameters (`LProgramRank`), its postcondition (`PostFits`) and its call specification
(`LCallSpec.PreservesFits`) do, so an invariant of such a rank stores it; rank inference finds it
(`plwp_hasRank`). At the empty hypothesis `plwp` is the greatest fixed point of its step
(`plwp_eq_gfp`), so it fits when the step preserves fitting (`fits_lwpStep_of_le`); at another
hypothesis its closure quantifies over intermediate postconditions, which need not fit. Each part
of the step fits: the masked model update (`fits_mupd_of_le`) with the history and the temporal
interpretation it threads (`fits_historyTInterp_of_le`), the update of a thread
(`lwp.fits_mupdAt_of_le`), a step of the thread with its rounds (`lwp.fits_step_of_le`), the
postcondition of a forked thread (`lwp.fits_liftTerm`) and a call (`LCallSpec.fits_call`). Each
statement under the bound has its short form at `m = b`.

## Main statements
`PostFits`, `FitsConf`, `LCallSpec.PreservesFits`, `fits_mupd_of_le`, `fits_lwpPre_of_le`,
`fits_lwpStep_of_le`, `fits_plwp_of_le`, `fits_plwp`, `plwp_hasRank` -/

@[expose] public section

namespace Lantana

open Iris NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U]
  {d : Label Ordinal.{2} B GF U → iProp B GF} {b m : Ordinal.{2}}

/-- What has the rank zero fits at every rank. -/
private theorem fits_of_rank_zero {P : iProp B GF} [HasRank P Rank.zero] : Fits m P :=
  HasRank.fits_of_le (Rank.zero_le m)

/-! ## Configurations whose postcondition fits -/

section Conf

variable {Expr Val : Type}

/-- The postcondition of the configuration `a` fits at `b`: a thread, a mask and an expression
have no rank, so this is all that a configuration needs to fit at `b`. -/
def PostFits (b : Ordinal.{2}) (a : LConf B GF Expr Val) : Prop :=
  ∀ v, Fits b (a.2.2.2 v)

/-- The family `W` fits at `b` at every configuration whose postcondition fits at `b`. -/
def FitsConf (b : Ordinal.{2}) (W : LConf B GF Expr Val → iProp B GF) : Prop :=
  ∀ a, PostFits b a → Fits b (W a)

end Conf

/-! ## Call specifications that preserve fitting -/

section CallSpec

variable {Expr State Event Val : Type} [Language Expr State Event Val]
  {J J' : LCallSpec B GF Expr Val}

/-- The call specification `J` preserves fitting at `b`: for a family that fits at `b`, a call
whose postcondition fits at `b` fits at `b`, by any thread at any mask. -/
class LCallSpec.PreservesFits (J : LCallSpec B GF Expr Val) (b : Ordinal.{2}) : Prop where
  /-- The specification preserves fitting at `b`. -/
  fits : ∀ W : LConf B GF Expr Val → iProp B GF, FitsConf b W →
    ∀ i E e Q, PostFits b (i, E, e, Q) → Fits b (J.spec W i E e Q)

/-- The specification with no call preserves fitting. -/
instance LCallSpec.PreservesFits.empty (b : Ordinal.{2}) :
    (∅ : LCallSpec B GF Expr Val).PreservesFits b where
  fits _ _ _ _ _ _ _ := fits_false b

/-- A union preserves fitting when both sides do. -/
instance LCallSpec.PreservesFits.union [hJ : J.PreservesFits b] [hJ' : J'.PreservesFits b] :
    (J ∪ J').PreservesFits b where
  fits W hW i E e Q ha := (hJ.fits W hW i E e Q ha).or (hJ'.fits W hW i E e Q ha)

/-- A specification by triples preserves fitting at `b` when its pre- and postconditions fit at
`b`. -/
theorem LCallSpec.PreservesFits.triples {α : Type _} {P : α → ThreadId → iProp B GF}
    {e : α → Expr} {E : α → NSet Name} {Φ : α → ThreadId → Val → iProp B GF}
    (hP : ∀ a i, Fits b (P a i)) (hΦ : ∀ a i v, Fits b (Φ a i v)) :
    (LCallSpec.triples P e E Φ).PreservesFits b where
  fits _ _ i _ _ _ ha := Fits.exists fun a => (hP a i).sep ((fits_pure _ _).sep
    (Fits.forall fun v => (hΦ a i v).wand (ha v)))

/-- A family preserves fitting at `b` when its tokens fit at `b` and each member preserves
fitting at `b`. -/
theorem LCallSpec.PreservesFits.family {α : Type _} {tok : α → iProp B GF}
    {J : α → LCallSpec B GF Expr Val} (htok : ∀ a, Fits b (tok a))
    (hJ : ∀ a, (J a).PreservesFits b) : (LCallSpec.family tok J).PreservesFits b where
  fits W hW i E e Q ha := Fits.exists fun a => (htok a).sep ((hJ a).fits W hW i E e Q ha)

/-- A call of a specification that preserves fitting at `b`, into a family that fits at `b`, fits
at `b` where its postcondition does. -/
theorem LCallSpec.fits_call {Ectx : Type} [EvContext Expr Ectx] (hJ : J.PreservesFits b)
    (W : LConf B GF Expr Val → iProp B GF) (hW : FitsConf b W) :
    FitsConf b (J.call (Ectx := Ectx) W) := by
  rintro ⟨i, E, e, Φ⟩ ha
  rw [LCallSpec.call_eq]
  exact Fits.exists fun K => Fits.exists fun e' => (fits_pure _ _).sep
    (hJ.fits W hW i E e' _ fun v => hW _ ha)

end CallSpec

/-! ## The masked model update -/

section ModelUpdate

variable {Idx : Type} [ModelIn Idx B] {E₁ E₂ : NSet Name} {P : iProp B GF}

/-- The model update at a position under `.rank b` of what fits at `m` fits at `m`. -/
theorem fits_mupdFancy_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m) {n : Nat}
    (hP : Fits m P) : Fits m (mupdFancy (Idx := Idx) (.rank b) d E₁ E₂ n P) :=
  fits_fupd_of_le hbm hm (fits_mupdBase_of_le hbm hm (fits_fupd_of_le hbm hm hP))

/-- The model update at a position under `.rank b` of what fits at `b` fits at `b`. -/
theorem fits_mupdFancy [DecBelow d b] (hb : Rank.zero < b) {n : Nat} (hP : Fits b P) :
    Fits b (mupdFancy (Idx := Idx) (.rank b) d E₁ E₂ n P) :=
  fits_mupdFancy_of_le (Std.le_refl b) hb hP

variable {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- **The masked model update under `.rank b` of what fits at `m` fits at `m`**, where the program
parameters do: the history and the temporal interpretation it threads fit there. -/
theorem fits_mupd_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) (hX : Fits m P) :
    Fits m (mupd (Expr := Expr) (.rank b) d E₁ E₂ P) :=
  Fits.forall fun h => Fits.forall fun n => Fits.forall fun σ => Fits.forall fun tp =>
    (fits_historyTInterp_of_le hbm hm hP h n σ tp).wand <| fits_mupdFancy_of_le hbm hm <|
    (fits_historyTInterp_of_le hbm hm hP h n σ tp).sep hX

/-- **The masked model update under `.rank b` of what fits at `b` fits at `b`.** -/
theorem fits_mupd [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) (hX : Fits b P) :
    Fits b (mupd (Expr := Expr) (.rank b) d E₁ E₂ P) :=
  fits_mupd_of_le (Std.le_refl b) hb hP hX

end ModelUpdate

/-! ## The parts of the step -/

section Step

variable {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {i : ThreadId} {E : NSet Name} {e : Expr}

/-- The update of a thread under `.rank b` of what fits at `m` fits at `m`. -/
theorem lwp.fits_mupdAt_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) {X : iProp B GF} (hX : Fits m X) :
    Fits m (lwp.mupdAt (Ectx := Ectx) (.rank b) d i E e X) :=
  Fits.forall fun _ => Fits.forall fun h => Fits.forall fun n => Fits.forall fun σ =>
    Fits.forall fun tp => (fits_pure _ _).imp <| (fits_pure _ _).imp <|
    (fits_historyTInterp_of_le hbm hm hP h n σ tp).wand <| fits_mupdFancy_of_le hbm hm <|
    (fits_historyTInterp_of_le hbm hm hP h n σ tp).sep hX

/-- The update of a thread under `.rank b` of what fits at `b` fits at `b`. -/
theorem lwp.fits_mupdAt [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) {X : iProp B GF} (hX : Fits b X) :
    Fits b (lwp.mupdAt (Ectx := Ectx) (.rank b) d i E e X) :=
  lwp.fits_mupdAt_of_le (Std.le_refl b) hb hP hX

/-- One step of a thread under `.rank b` fits at `m` when what holds after it does: its masked
updates, model updates and rounds fit, and so does the history it extends. -/
theorem lwp.fits_step_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) {ν : Expr → Nat → List Expr → iProp B GF}
    (hν : ∀ e₂ len efs, Fits m (ν e₂ len efs)) :
    Fits m (lwp.step (Ectx := Ectx) (.rank b) d i E e ν) :=
  Fits.forall fun _ => Fits.forall fun h => Fits.forall fun n => Fits.forall fun σ₁ =>
    Fits.forall fun tp => (fits_pure _ _).imp <| (fits_pure _ _).imp <|
    (fits_historyTInterp_of_le hbm hm hP h n σ₁ tp).wand <| fits_fupd_of_le hbm hm <|
    fits_mupdBase_of_le hbm hm <| (fits_pure _ _).sep <| Fits.forall fun _ =>
    Fits.forall fun e₂ => Fits.forall fun σ₂ => Fits.forall fun efs => (fits_pure _ _).wand <|
    fits_mprog_of_le hbm hm <| fits_mphys_of_le hbm hm <| fits_mupdBase_of_le hbm hm <|
    fits_fupd_of_le hbm hm <|
    (fits_historyTInterp_of_le hbm hm hP _ _ σ₂ _).sep (hν e₂ tp.length efs)

/-- One step of a thread under `.rank b` fits at `b` when what holds after it does. -/
theorem lwp.fits_step [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) {ν : Expr → Nat → List Expr → iProp B GF}
    (hν : ∀ e₂ len efs, Fits b (ν e₂ len efs)) :
    Fits b (lwp.step (Ectx := Ectx) (.rank b) d i E e ν) :=
  lwp.fits_step_of_le (Std.le_refl b) hb hP hν

/-- The postcondition of a forked thread fits where the postcondition of forked threads does: its
termination has the rank zero. -/
theorem lwp.fits_liftTerm {Φ : ThreadId → Val → iProp B GF} (hΦ : ∀ j v, Fits m (Φ j v))
    (j : ThreadId) (v : Val) : Fits m (lwp.liftTerm j Φ v) :=
  fits_of_rank_zero.sep (hΦ j v)

/-! ## The step functionals -/

variable {J : LCallSpec B GF Expr Val}

/-- **The step functional under `.rank b` preserves fitting at `m`**: at a value, the model update
into the postcondition fits; otherwise the step fits, with the reduct at the postcondition of the
configuration and every forked thread at that of forked threads. -/
theorem fits_lwpPre_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m)
    (W : LConf B GF Expr Val → iProp B GF) (hW : FitsConf m W) :
    FitsConf m (lwpPre (Ectx := Ectx) (.rank b) d W) := by
  rintro ⟨i, E, e, Φ⟩ hΦ
  cases h : toVal e with
  | some v =>
    rw [lwpPre_of_toVal_some h]
    exact fits_mupd_of_le hbm hm hP (hΦ v)
  | none =>
    rw [lwpPre_of_toVal_none h]
    exact lwp.fits_step_of_le hbm hm hP fun e₂ len efs => (hW (i, E, e₂, Φ) hΦ).sep
      (Fits.bigSepL fun j ef => hW _ (lwp.fits_liftTerm hP.fits_forkPost (len + j)))

/-- **The step functional under `.rank b` preserves fitting at `b`.** -/
theorem fits_lwpPre [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b)
    (W : LConf B GF Expr Val → iProp B GF) (hW : FitsConf b W) :
    FitsConf b (lwpPre (Ectx := Ectx) (.rank b) d W) :=
  fits_lwpPre_of_le (Std.le_refl b) hb hP W hW

/-- **One step against `J` under `.rank b` preserves fitting at `m`**, where `J` does: the update
of the thread into a step of the program or a call. -/
theorem fits_lwpStep_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) (hJ : J.PreservesFits m)
    (W : LConf B GF Expr Val → iProp B GF) (hW : FitsConf m W) :
    FitsConf m (lwpStep (Ectx := Ectx) (.rank b) d J W) := by
  rintro ⟨i, E, e, Φ⟩ hΦ
  cases h : toVal e with
  | some v =>
    rw [lwpStep_of_toVal_some h]
    exact fits_mupd_of_le hbm hm hP (hΦ v)
  | none =>
    rw [lwpStep_of_toVal_none h]
    exact lwp.fits_mupdAt_of_le hbm hm hP
      ((fits_lwpPre_of_le hbm hm hP W hW _ hΦ).or (LCallSpec.fits_call hJ W hW _ hΦ))

/-- **One step against `J` under `.rank b` preserves fitting at `b`.** -/
theorem fits_lwpStep [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) (hJ : J.PreservesFits b)
    (W : LConf B GF Expr Val → iProp B GF) (hW : FitsConf b W) :
    FitsConf b (lwpStep (Ectx := Ectx) (.rank b) d J W) :=
  fits_lwpStep_of_le (Std.le_refl b) hb hP hJ W hW

/-! ## The weakest precondition -/

/-- **The weakest precondition under `.rank b` fits at `m`**, at every thread and mask, where its
program parameters, its call specification and its postcondition do: at the empty hypothesis it
is the greatest fixed point of a step that preserves fitting. -/
theorem fits_plwp_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) (hJ : J.PreservesFits m)
    {Φ : Val → iProp B GF} (hΦ : PostFits m (i, E, e, Φ)) :
    Fits m (plwp (Ectx := Ectx) (.rank b) d J ⊥ i E e Φ) := by
  change Fits m (plwpConf (Ectx := Ectx) (.rank b) d J ⊥ (i, E, e, Φ))
  rw [plwp_eq_gfp]
  exact fits_gfp_on (PostFits m) lwpStep_monotone (fits_lwpStep_of_le hbm hm hP hJ) hΦ

/-- **The weakest precondition under `.rank b` fits at `b`**, where its program parameters, its
call specification and its postcondition do. -/
theorem fits_plwp [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) (hJ : J.PreservesFits b)
    {Φ : Val → iProp B GF} (hΦ : PostFits b (i, E, e, Φ)) :
    Fits b (plwp (Ectx := Ectx) (.rank b) d J ⊥ i E e Φ) :=
  fits_plwp_of_le (Std.le_refl b) hb hP hJ hΦ

/-! ## Rank inference -/

/-- Rank inference: a weakest precondition under `.rank b` has the maximum of `b`, of the rank of
the program parameters and of that of its postcondition. -/
instance plwp_hasRank {s r t t' : Ordinal.{2}} {Φ : Val → iProp B GF} [DecBelow d b]
    [hP : LProgramRank B GF Expr State Event Val s] [∀ v, HasRank (Φ v) r]
    [h : RankLe (Rank.succ Rank.zero) b] [e₁ : RankEq (max s r) t'] [e₂ : RankEq (max b t') t]
    [J.PreservesFits t] :
    HasRank (plwp (Ectx := Ectx) (.rank b) d J ⊥ i E e Φ) t := by
  obtain ⟨rfl⟩ := e₁
  obtain ⟨rfl⟩ := e₂
  have hb : b ≤ max b (max s r) := Std.left_le_max
  have hs : s ≤ max b (max s r) := Std.le_trans Std.left_le_max Std.right_le_max
  have hr : r ≤ max b (max s r) := Std.le_trans Std.right_le_max Std.right_le_max
  exact ⟨fits_plwp_of_le hb (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) hb)
    (hP.mono hs) ‹_› fun v => HasRank.fits_of_le hr⟩

end Step

end Lantana

end
