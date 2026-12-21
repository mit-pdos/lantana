/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Fits
public import Lantana.ProgramLogic.Temporal

/-! # Records, guarantees and the temporal interpretation fit under a bound

Under the bound `.rank b`, at a decoder that fits below `b` (`DecBelow d b`), the records, the
guarantees of what fits, every entry of the registry, the registry state and the temporal
interpretation fit at every rank `m` above zero, from `b` up, at which the program parameters fit
(`LProgramRank`), as the package's masked update does (`fits_fupd_of_le`); each has its short form
at `m = b`. A record fits because it ranges over the systems that fit under the bound
(`FitSys`): a system stands on the left of a wand in its body. It fits at every level, by
well-founded induction on the level, with no relation between the levels and `b`. The entries
fit because their invariants are at labels under the bound, which the decoder reads into what
fits at `b`. The tokens fit at every rank above their labels.

## Main statements
`fits_record`, `fits_guarAt`, `fits_regEntryInterp`, `fits_regEntries`, `fits_regStateFull`,
`fits_historyTInterp`, `fits_alwaysIGuarAt`, `fits_untilIGuar`, `fits_untilIDoneGuar` -/

@[expose] public section

namespace Lantana

open Iris NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U]
  {Expr State Event Val : Type} {Idx : Type} [ModelIn Idx B] [TraceIn Expr State Event B]
  {d : Label Ordinal.{2} B GF U → iProp B GF} {b m : Ordinal.{2}}

/-- What has the rank zero fits at every rank. -/
private theorem fits_of_rank_zero {P : iProp B GF} [HasRank P Rank.zero] : Fits m P :=
  HasRank.fits_of_le (Rank.zero_le m)

/-! ## Systems that fit under a rank -/

/-- Under the bound `.rank b`, to fit under the bound is to fit at `b`. -/
theorem fitsUnder_rank_iff {P : iProp B GF} : FitsUnder (.rank b) P ↔ Fits b P :=
  ⟨fun h => h b rfl, fun h _ e => by cases e; exact h⟩

/-! ## The registry -/

/-- The entries fit at `m` when their interpretation does. -/
theorem fits_regEntries {Hd : Nat → RegEntry (EventCfg Expr State Event) → iProp B GF}
    (hHd : ∀ p e, Fits m (Hd p e)) (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    Fits m (regEntries Hd l) :=
  Fits.bigSepL fun _ pe => (Fits.exists fun _ => fits_of_rank_zero).sep (hHd pe.1 pe.2)

/-- The registry state fits at `m` when the interpretation of its entries does. -/
theorem fits_regStateWith {Hd : Nat → RegEntry (EventCfg Expr State Event) → iProp B GF}
    (hHd : ∀ p e, Fits m (Hd p e)) : Fits m (regStateWith Hd) :=
  Fits.exists fun l => fits_of_rank_zero.sep (fits_regEntries hHd l)

/-! ## The parts of a record with no bound -/

section Parts

variable [LProgramG B GF Expr State Event Val]

/-- The history interpretation fits where the state interpretation does. -/
theorem fits_historyInterp (hP : LProgramRank B GF Expr State Event Val m)
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    Fits m (historyInterp h n σ tp : iProp B GF) :=
  (fits_pure _ _).sep (fits_of_rank_zero.sep (hP.fits_stateInterp _ _ _))

/-- A system that fits at `m` and records that fit at `m` give what fits at `m`. -/
theorem fits_readsWith {s : Ordinal.{0}}
    {R : ∀ s' : Ordinal.{0}, s' < s → TrProp (EventCfg Expr State Event) → Nat → iProp B GF}
    (hR : ∀ s' hs G p, Fits m (R s' hs G p)) {Sys : SysT B GF Expr State}
    (hSys : ∀ n σ tp, Fits m (Sys n σ tp)) : Fits m (readsWith s R Sys) :=
  Fits.intuitionistically <| Fits.forall fun n => Fits.forall fun σ => Fits.forall fun tp =>
    Fits.forall fun _ => Fits.forall fun p => Fits.forall fun s' => Fits.forall fun hs =>
    Fits.forall fun G => fits_of_rank_zero.wand <| (hSys n σ tp).wand <|
    (hSys n σ tp).sep (hR s' hs G p)

end Parts

/-! ## Records and guarantees -/

section Records

variable [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- The one-step property under `.rank b` of a system that fits at `m` fits at `m`. -/
theorem fits_sysStep [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) (s : Ordinal.{0})
    {Sys : SysT B GF Expr State} (hSys : ∀ n σ tp, Fits m (Sys n σ tp)) :
    Fits m (sysStep (.rank b) d s Sys) :=
  Fits.intuitionistically <| Fits.forall fun h => Fits.forall fun n => Fits.forall fun σ =>
    Fits.forall fun tp => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => Fits.forall fun _ => (fits_pure _ _).wand <|
    ((fits_historyInterp hP h n σ tp).sep (fits_of_rank_zero.sep (hSys n σ tp))).wand <|
    fits_fupd_of_le hbm hm <| Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
    Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ => Fits.exists fun _ =>
    Fits.exists fun _ => Fits.exists fun _ => (fits_pure _ _).sep <| fits_of_rank_zero.sep <|
    (fits_historyInterp hP _ _ _ _).sep <| fits_of_rank_zero.sep (hSys _ _ _)

/-- **A record under `.rank b` fits at `m`**, at every level, by well-founded induction on the
level: its system fits at `b`, the records it reads fit by induction, and its update is under
the bound. -/
theorem fits_record_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) (s : Ordinal.{0})
    (G : TrProp (EventCfg Expr State Event)) (n : Nat) :
    Fits m (record (.rank b) d s G n) := by
  induction s using Ordinal.lt_wf.induction generalizing G n with
  | _ s IH =>
    rw [record_unfold]
    have hSys (Sys : FitSys (B := B) (GF := GF) (Expr := Expr) (State := State) (.rank b))
        (n : Nat) (σ : State) (tp : ThreadPool Expr) : Fits m (Sys.1 n σ tp) :=
      (fitsUnder_rank_iff.1 (Sys.2 n σ tp)).mono hbm
    exact Fits.intuitionistically <| Fits.forall fun Sys => Fits.forall fun _ =>
      Fits.forall fun h => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
      Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
      Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun σ =>
      Fits.forall fun tp => (fits_sysStep hbm hm hP s (hSys Sys)).wand <|
      (fits_readsWith (fun s' hs G p => IH s' hs G p) (hSys Sys)).wand <|
      (fits_pure _ _).wand <| fits_of_rank_zero.wand <|
      ((fits_historyInterp hP h _ σ tp).sep (fits_of_rank_zero.sep (hSys Sys _ σ tp))).wand <|
      fits_fupd_of_le hbm hm (fits_pure _ _)

/-- **A record under `.rank b` fits at `b`**, at every level. -/
theorem fits_record [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) (s : Ordinal.{0})
    (G : TrProp (EventCfg Expr State Event)) (n : Nat) :
    Fits b (record (.rank b) d s G n) :=
  fits_record_of_le (Std.le_refl b) hb hP s G n

/-- **A guarantee under `.rank b` of what fits at `m` fits at `m`.** -/
theorem fits_guarAt_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) (s : Ordinal.{0}) {Q : iProp B GF}
    (hQ : Fits m Q) (G : TrProp (EventCfg Expr State Event)) :
    Fits m (guarAt (.rank b) d s Q G) :=
  Fits.intuitionistically <| Fits.forall fun h => Fits.forall fun n => Fits.forall fun σ =>
    Fits.forall fun tp => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ =>
    ((fits_historyInterp hP h n σ tp).sep (fits_of_rank_zero.sep hQ)).wand
      (fits_record_of_le hbm hm hP s G n)

/-- **A guarantee under `.rank b` of what fits at `b` fits at `b`.** -/
theorem fits_guarAt [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) (s : Ordinal.{0}) {Q : iProp B GF}
    (hQ : Fits b Q) (G : TrProp (EventCfg Expr State Event)) :
    Fits b (guarAt (.rank b) d s Q G) :=
  fits_guarAt_of_le (Std.le_refl b) hb hP s hQ G

end Records

/-! ## The temporal interpretation -/

section Interp

variable [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- **Every entry of the registry under `.rank b` fits at `m`**: an invariant at a label under the
bound fits at `b`, and so does what the decoder reads at such a label, whose guarantee then fits;
a record fits. -/
theorem fits_regEntryInterp_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) (p : Nat)
    (e : RegEntry (EventCfg Expr State Event)) :
    Fits m (regEntryInterp (.rank b) d p e) := by
  have hlt {r : Ordinal.{2}} (hr : RankIn r (.rank b)) : r < m :=
    Std.lt_of_lt_of_le (RankIn.lt (h := hr)) hbm
  have hdec {c : Label Ordinal.{2} B GF U} (hc : RankIn c.1 (.rank b)) : Fits m (d c) :=
    (DecBelow.fits c (RankIn.lt (h := hc))).mono hbm
  cases e with
  | mark => exact fits_true m
  | always s N G =>
    exact Fits.exists fun c => fits_pure_sep fun hc =>
      (fits_invAt (hlt hc)).sep (fits_guarAt_of_le hbm hm hP s (hdec hc) G)
  | «until» s N k G₁ G₂ =>
    exact Fits.exists fun c => Fits.exists fun c₁ => fits_pure_sep fun ⟨hc, hc₁, _⟩ =>
      (fits_invAt (hlt hc)).sep (fits_guarAt_of_le hbm hm hP s (hdec hc₁) G₁)
  | record s G => exact fits_record_of_le hbm hm hP s G p

/-- **Every entry of the registry under `.rank b` fits at `b`.** -/
theorem fits_regEntryInterp [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) (p : Nat)
    (e : RegEntry (EventCfg Expr State Event)) :
    Fits b (regEntryInterp (.rank b) d p e) :=
  fits_regEntryInterp_of_le (Std.le_refl b) hb hP p e

/-- The registry state under `.rank b` fits at `m`. -/
theorem fits_regState_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) :
    Fits m (regState (Idx := Idx) (Expr := Expr) (State := State) (Event := Event) (.rank b) d) :=
  fits_regStateWith (fits_regEntryInterp_of_le hbm hm hP)

/-- The registry state under `.rank b` fits at `b`. -/
theorem fits_regState [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) :
    Fits b (regState (Idx := Idx) (Expr := Expr) (State := State) (Event := Event) (.rank b) d) :=
  fits_regState_of_le (Std.le_refl b) hb hP

/-- **The interpretation of the temporal layer under `.rank b` fits at `m`.** -/
theorem fits_regStateFull_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) :
    Fits m (regStateFull (Idx := Idx) (Expr := Expr) (State := State) (Event := Event)
      (.rank b) d) :=
  (fits_regState_of_le hbm hm hP).sep (Fits.exists fun _ => fits_of_rank_zero)

/-- **The interpretation of the temporal layer under `.rank b` fits at `b`.** -/
theorem fits_regStateFull [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) :
    Fits b (regStateFull (Idx := Idx) (Expr := Expr) (State := State) (Event := Event)
      (.rank b) d) :=
  fits_regStateFull_of_le (Std.le_refl b) hb hP

/-- **What the program logic threads between steps under `.rank b` fits at `m`**: the history
interpretation where the state interpretation fits, and the interpretation of the temporal
layer. -/
theorem fits_historyTInterp_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m)
    (hP : LProgramRank B GF Expr State Event Val m) (h : List (HistEntry Expr State Event))
    (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    Fits m (historyTInterp (Idx := Idx) (.rank b) d h n σ tp) :=
  (fits_historyInterp hP h n σ tp).sep (fits_regStateFull_of_le hbm hm hP)

/-- **What the program logic threads between steps under `.rank b` fits at `b`.** -/
theorem fits_historyTInterp [DecBelow d b] (hb : Rank.zero < b)
    (hP : LProgramRank B GF Expr State Event Val b) (h : List (HistEntry Expr State Event))
    (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    Fits b (historyTInterp (Idx := Idx) (.rank b) d h n σ tp) :=
  fits_historyTInterp_of_le (Std.le_refl b) hb hP h n σ tp

end Interp

/-! ## The tokens

A token holds an invariant at its label and first-order parts: it fits at every rank above its
label, as the invariant does (`fits_invAt`). -/

section Tokens

variable {s : Ordinal.{0}} {N : Namespace} {c : Label Ordinal.{2} B GF U}
  {G G₁ G₂ : TrProp (EventCfg Expr State Event)}

/-- An `always` token fits at every rank above its label. -/
theorem fits_alwaysIGuarAt (hc : c.1 < m) : Fits m (alwaysIGuarAt s N c G) :=
  HasRank.fits_of_le (Rank.succ_le_of_lt hc)

/-- The persistent part of an until fits at every rank above its label. -/
theorem fits_untilIGuarPers {k : OblId} (hc : c.1 < m) :
    Fits m (untilIGuarPers s N k c G₁ G₂) :=
  HasRank.fits_of_le (Rank.succ_le_of_lt hc)

/-- An until token fits at every rank above its label. -/
theorem fits_untilIGuar {k : OblId} {q : Qp} (hc : c.1 < m) :
    Fits m (untilIGuar s N k q c G₁ G₂) :=
  HasRank.fits_of_le (Rank.succ_le_of_lt hc)

/-- A fulfilled until fits where its right formula does. -/
theorem fits_untilIDoneGuar {k : OblId} {Q : iProp B GF} (hQ : Fits m Q) :
    Fits m (untilIDoneGuar k Q) := by
  rw [untilIDoneGuar_unfold]
  exact hQ.sep fits_of_rank_zero

end Tokens

end Lantana

end
