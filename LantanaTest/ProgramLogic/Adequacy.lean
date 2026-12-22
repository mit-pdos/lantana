/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Adequacy.Safety
public import LantanaTest.ProgramLogic.WeakestPre.Fits
public import LantanaTest.ProgramLogic.WeakestPre.Steps

/-! # Tests of adequacy

At the language of workers and its closed base (`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`),
in a closed world: the ghost state of invariants over the native labels, the decoder that reads a
native label as its proposition, and the bound `.rank 1`. The initial element of the base is the
initial element of the cells of the model and of the trace layer. Every fair run of the worker
`[work 1]` is safe (`plwp_adequacy_safety`), and it satisfies, beside safety, the always of an
always registered at its start (`plwp_adequacy_temporal_safety`), with the standard axioms only.
See `Lantana/ProgramLogic/Adequacy/`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Adequacy

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open LantanaTest.ProgramLogic.WeakestPre
open LantanaTest.ProgramLogic.WeakestPre.Lang
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## The closed world -/

/-- The ghost state of the closed world: the invariants, over the native labels. -/
abbrev GF : Type 3 → Type 3 := Over NativeOnly RegF

/-- The decoder: a native label reads as its proposition. -/
abbrev d : Label Ordinal.{2} Base GF NativeOnly → iProp Base GF := dec nativeOnlyInterp

/-- The rank of the bound of the runs. -/
abbrev one : Ordinal.{2} := Rank.succ Rank.zero

/-- The initial element of the closed base, the initial element of the cells of the model and of
the trace layer, is initial under every bound, with the user's resource `emp`. -/
theorem initial (β : Bound Ordinal.{2}) (st : HistEntry Exp St Unit) :
    Initial (U := NativeOnly) β
      (iprop(ownBaseIn (modelInit Empty 0) ∗ ownBaseIn (traceInit st) ∗ emp) : iProp Base GF) := by
  have hv : ✓ ((modelInit Empty 0, traceInit st) : ModelR Empty × TraceR Exp St Unit) :=
    ⟨modelInit_valid Empty 0, traceInit_valid st⟩
  obtain ⟨w, hw⟩ := initial_ownBase (U := NativeOnly) (GF := GF) (β := β)
    (b := ((modelInit Empty 0, traceInit st) : Base)) hv
  have hpair : (ownBase ((modelInit Empty 0, traceInit st) : Base) : iProp Base GF) ⊢
      ownBaseIn (modelInit Empty 0) ∗ ownBaseIn (traceInit st) :=
    (ownBase_pair' (I := Ordinal.{2}) (GF := GF) (modelInit Empty 0) (traceInit st)).1
  exact ⟨w, sep_mono_left (hpair.trans (sep_mono_right sep_emp.2)) w hw⟩

/-! ## Safety -/

/-- **Every fair run of the worker `[work 1]` is safe**: no thread is ever stuck. Its premise
gives the ledger the empty bill of the worker, and the worker its termination token. -/
theorem work_safety {τ : Trace (EventCfg Exp St Unit)} (hτ : FairFrom Empty () [.work 1] τ) :
    safetyIris 0 (fun _ _ => True) τ := by
  refine plwp_adequacy_safety (β := .rank one) 0 (fun _ _ => True)
    (fun es => initial _ ((), [.work 1], es)) ?_ Nat.zero_lt_one hτ
  rw [initPieces, show List.range [Exp.work 1].length = [0] from rfl]
  iintro - HT -
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨HN, HB⟩
  icases HN $$ %(not_crashed [Exp.work 1] () 0) with ⟨HA, HK⟩
  imodintro
  iexists d
  iapply NoStepIndex.fupd_intro
  isplitl [HB]
  · rw [stateInterp_eq]
    unfold ledger
    iapply BigSepL.bigSepL_singleton.mpr
    iexists ∅
    iframe HB
    iapply Obl.fuels_empty
  imod Th.terminate ⊤ 0 $$ HA HK with HD
  iapply mupd_intro
  iapply BigSepL.bigSepL_singleton.mpr
  iapply Steps.step 0
  iapply Steps.finish
  unfold lwp.liftTerm
  iframe HD

/-! ## An always and safety -/

/-- The native label of `True` at the rank zero. -/
abbrev trueLabel : Label Ordinal.{2} Base GF NativeOnly :=
  ⟨Rank.zero, NativeLabel.native (repr Rank.zero iprop(True))⟩

/-- The decoder reads the label as `True`. -/
theorem d_trueLabel : d trueLabel = iprop(True) :=
  ReadsNative.read_repr (D := nativeOnlyInterp) (fits_true _)

/-- Safety with a weaker property of the value. -/
example {τ : Trace (EventCfg Exp St Unit)} (hτ : FairFrom Empty () [.work 1] τ) :
    safetyIris 0 (fun _ v => v = v) τ :=
  safetyIris_mono (fun _ _ => rfl) τ (work_safety hτ)

/-- **Every fair run of the worker `[work 1]` is always as an always registered at its start
says, and it is safe**: the premise allocates the always of `True` at the level zero, which
guarantees its always at the level one. -/
theorem work_always_safety {τ : Trace (EventCfg Exp St Unit)}
    (hτ : FairFrom Empty () [.work 1] τ) :
    (□ₜ (⌜True⌝ₜ : TrProp (EventCfg Exp St Unit))) τ ∧ safetyIris 0 (fun _ _ => True) τ := by
  refine plwp_adequacy_temporal_safety (Rank.lt_succ _) (Fits.ledgerRank.mono (Rank.zero_le one)) 0
    (fun _ _ => True) (fun es => initial _ ((), [.work 1], es)) ?_ Nat.zero_lt_one hτ
  rw [initPieces, show List.range [Exp.work 1].length = [0] from rfl]
  iintro - HT -
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨HN, HB⟩
  icases HN $$ %(not_crashed [Exp.work 1] () 0) with ⟨HA, HK⟩
  imodintro
  iexists d
  isplitr
  · ipureintro
    infer_instance
  iapply NoStepIndex.fupd_intro
  isplitl [HB]
  · rw [stateInterp_eq]
    unfold ledger
    iapply BigSepL.bigSepL_singleton.mpr
    iexists ∅
    iframe HB
    iapply Obl.fuels_empty
  imod Th.terminate ⊤ 0 $$ HA HK with HD
  imod alwaysIGuarAt_alloc (s := Rank.zero) (N := nroot) (T := ⌜True⌝ₜ) (c := trueLabel)
    d_trueLabel $$ [] [] with #HI
  · iapply guarAt_true
  · itrivial
  iapply mupd_intro
  iexists Rank.succ Rank.zero, alwaysIGuarAt Rank.zero nroot trueLabel ⌜True⌝ₜ
  isplitr
  · iapply guarAt_alwaysIGuarAt (Rank.lt_succ _)
  isplitr
  · iexact HI
  iintro -
  iapply mupd_intro
  iapply BigSepL.bigSepL_singleton.mpr
  iapply Steps.step 0
  iapply Steps.finish
  unfold lwp.liftTerm
  iframe HD

/--
info: 'LantanaTest.ProgramLogic.Adequacy.work_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms work_safety

/--
info: 'LantanaTest.ProgramLogic.Adequacy.work_always_safety' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms work_always_safety

end LantanaTest.ProgramLogic.Adequacy
