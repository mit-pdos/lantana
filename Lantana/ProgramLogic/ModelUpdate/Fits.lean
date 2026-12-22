/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.ModelUpdate.Defs
public import Lantana.ProgramLogic.RecordFits

/-! # The masked model update fits under a rank

Under the bound `.rank b`, at a decoder that fits below `b`, the model update at a position and
the masked model update of what fits at `m` fit at every rank `m` above zero, from `b` up: the
masked updates and the model's rounds fit there (`Lantana/Model/Fits.lean`), and so do the history
and the temporal interpretation that the masked model update threads, where the program
parameters do (`fits_historyTInterp_of_le`). Each has its short form at `m = b`.

## Main statements
`fits_mupdFancy_of_le`, `fits_mupd_of_le` -/

@[expose] public section

namespace Lantana

open Iris NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
  {d : Label Ordinal.{2} B GF U → iProp B GF} {b m : Ordinal.{2}} {E₁ E₂ : NSet Name}
  {P : iProp B GF}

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

end Lantana

end
