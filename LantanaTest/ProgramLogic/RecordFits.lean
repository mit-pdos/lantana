/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.RecordFits
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the fitting of records, guarantees and the temporal interpretation

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, with a test program whose
state interpretation is a cell of the base, of rank zero: under any decoder that fits below `b`,
the records, the guarantees of what fits, the entries of the registry and the temporal
interpretation under `.rank b` fit at `b` and above, and a token at a label under the bound fits
at `b`; at a stratified decoder under `.rank 1` the temporal interpretation fits at `1` with no
hypothesis left. See `Lantana/ProgramLogic/RecordFits.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.RecordFits

open Iris Iris.BI NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open LantanaTest.ProgramLogic.TraceCells (Base Entry)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]

/-! ## A program of rank zero -/

/-- A test program over HeapLang: the state interpretation is the location `0` of the heap of the
base, which holds the number of threads; forked threads have no postcondition. -/
instance testProgram : LProgramG Base GF Exp State Empty Val where
  stateInterp _ _ tp := pointsTo (0 : Nat) (.own 1) tp.length
  forkPost _ _ := iprop(True)

/-- The parameters of the test program have the rank zero. -/
instance testProgramRank : LProgramRank Base GF Exp State Empty Val Rank.zero where
  fits_stateInterp _ _ tp := fits_pointsTo _ (0 : Nat) tp.length
  fits_forkPost _ _ := fits_true _

variable [Fairness.Assumptions Nat Exp State]

/-! ## Under a decoder that fits below the bound -/

section Below

variable {d : Label Ordinal.{2} Base GF U → iProp Base GF} {b m : Ordinal.{2}} [DecBelow d b]

/-- The temporal interpretation under `.rank b` fits at `b`. -/
example (hb : Rank.zero < b) (h : List (HistEntry Exp State Empty)) (n : Nat) (σ : State)
    (tp : ThreadPool Exp) : Fits b (historyTInterp (.rank b) d h n σ tp : iProp Base GF) :=
  fits_historyTInterp hb (testProgramRank.mono (Rank.zero_le b)) h n σ tp

/-- At every rank from `b` up. -/
example (hbm : b ≤ m) (hm : Rank.zero < m) (h : List (HistEntry Exp State Empty)) (n : Nat)
    (σ : State) (tp : ThreadPool Exp) :
    Fits m (historyTInterp (.rank b) d h n σ tp : iProp Base GF) :=
  fits_historyTInterp_of_le hbm hm (testProgramRank.mono (Rank.zero_le m)) h n σ tp

/-- A record fits at `b` at every level, whatever its property. -/
example (hb : Rank.zero < b) (s : Ordinal.{0}) (G : TrProp (EventCfg Exp State Empty)) (n : Nat) :
    Fits b (record (B := Base) (GF := GF) (.rank b) d s G n) :=
  fits_record hb (testProgramRank.mono (Rank.zero_le b)) s G n

/-- A guarantee of a cell of the base fits at `b`. -/
example (hb : Rank.zero < b) (s : Ordinal.{0}) (G : TrProp (EventCfg Exp State Empty)) :
    Fits b (guarAt (.rank b) d s (pointsTo (1 : Nat) (.own 1) (2 : Nat) : iProp Base GF) G) :=
  fits_guarAt hb (testProgramRank.mono (Rank.zero_le b)) s (HasRank.fits_of_le (Rank.zero_le b)) G

/-- Every entry of the registry fits at `b`. -/
example (hb : Rank.zero < b) (p : Nat) (e : Entry) :
    Fits b (regEntryInterp (B := Base) (GF := GF) (.rank b) d p e) :=
  fits_regEntryInterp hb (testProgramRank.mono (Rank.zero_le b)) p e

/-- An `always` token at a label under the bound fits at `b`. -/
example (s : Ordinal.{0}) (N : Namespace) (c : Label Ordinal.{2} Base GF U) [RankIn c.1 (.rank b)]
    (G : TrProp (EventCfg Exp State Empty)) : Fits b (alwaysIGuarAt s N c G) :=
  fits_alwaysIGuarAt RankIn.lt

end Below

/-! ## At a stratified decoder -/

/-- At a stratified decoder, the temporal interpretation under `.rank 1` fits at `1`, with no
hypothesis left. -/
example {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF} [Stratified D]
    (h : List (HistEntry Exp State Empty)) (n : Nat) (σ : State) (tp : ThreadPool Exp) :
    Fits (Rank.succ Rank.zero)
      (historyTInterp (.rank (Rank.succ Rank.zero)) (dec D) h n σ tp : iProp Base GF) :=
  fits_historyTInterp (Rank.lt_succ _) (testProgramRank.mono (Rank.zero_le _)) h n σ tp

end LantanaTest.ProgramLogic.RecordFits
