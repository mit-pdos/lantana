/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Callback
public import Lantana.ProgramLogic.Combined.WorldClaims
public import Lantana.BaseLogic.Ranks.ClosedWorldWith
public import Lantana.BaseLogic.Ranks.Logic
public import Lantana.BaseLogic.Ranks.Level
public import Lantana.BaseLogic.Ranks.Mask.Invariants
public import Lantana.BaseLogic.Ranks.Ghost.Lib.GenHeap
public import Lantana.HeapLang.Examples.Cameras
public import Lantana.Trace.Ranks.Adequacy.Safety

/-! # The reentrant callback at a rank of the tower

The callback of `LantanaTest/Foundations/Callback.lean` in the closed world `cbW` of the cameras
of the examples whose names are the cells. A cell is stored under the least rank (`lab`), and the
calls are the claims of the world at its successor (`cbClaims`): the body of a cell is the cell,
which fits where the knowledge fits. The calls of the task of a cell are known from the handle of
the cell (`task_knownAt`), and the program runs at the invariant state of the world, the decoder
at what is known (`main_lwp`); beside the cells, the world stores invariants natively
(`handle_inv_alloc`). The closed theorem (`safety`) allocates the state's ghost names, then
chooses that invariant state; it is the safety of the program. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.CallbackTower

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang Lantana.HeapLang.Examples NoStepIndex
open LantanaTest.Foundations.Callback

/-- The world: the cameras of the examples, with the cells as names at every rank. -/
abbrev cbW : WorldSig.{2} := WorldSig.closedWith (exG Empty) (ULift.{2} Loc)

instance : TemporalGpreS Empty Exp State Empty cbW.I cbW.G :=
  inferInstanceAs (TemporalGpreS Empty Exp State Empty Ordinals.Ordinal.{1} (exG Empty))

instance : HeapStateGpreS cbW.G := inferInstanceAs (HeapStateGpreS (exG Empty))

/-- The cell `l` is stored under the least rank. -/
abbrev lab (l : Loc) : cbW.Labels := cbW.label Rank.zero ⟨l⟩

/-- The handle of a cell fits at the successor of the least rank. -/
theorem fits_handle (N : Namespace) (c : Call) :
    Fits (Rank.succ Rank.zero) (handle (PROP := IProp cbW) lab N c) :=
  Fits.exists fun _ => (HasRank.fits_of_le (Rank.zero_le _)).sep HasRank.fits

section Here
variable [ModelGS Empty cbW.G] [HeapGS cbW.I cbW.G] {s : Stuckness}

omit [ModelGS Empty cbW.G] in
/-- A cell at a knowledge that fits at a rank fits there. -/
theorem fits_cell {b : cbW.I} {G : Call → IProp cbW} (hG : FitsAll b G) (l : Loc) :
    Fits b (cell G l) := by
  unfold cell
  exact Fits.exists fun _ => (HasRank.fits_of_le (Rank.zero_le _)).sep
    (Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => hG _).intuitionistically

/-- The claims of the world: the calls of tasks, at the successor of the least rank. The body of a
cell is the cell. -/
def cbClaims : lwp.WorldClaims Exp Val cbW Call (Rank.succ Rank.zero) where
  body G _ u := cell G u.down
  claims := tasks
  fits_body _ hG _ u := fits_cell hG u.down

/-- The invariant state of the world: the decoder at what is known. -/
instance invGS : InvGS cbW := cbClaims.invGS .NotStuck ∅

/-- **A call of the task of a cell is known** from the handle of the cell. -/
theorem task_knownAt (N : Namespace) (c : Call) : handle lab N c ⊢ cbClaims.known s ∅ c :=
  cbClaims.known_coind (fits_handle N) (fun _ hG hX c =>
    task_valid cbClaims.dec lab N _ (fun _ => hG.dec_label (Rank.le_refl _)) hX c) c

/-- **The program runs** at the invariant state of the world. -/
theorem main_lwp (N : Namespace) (k : Int) (i : ThreadId) :
    threadExpr (PROP := IProp cbW) i [] (main k) ∗ thCarriers i ∅ ⊢
      lWP (main k) @ i; ⊤ {{ v, ⌜v = .lit .unit⌝ ∗ threadExpr i [] (.val v) ∗
        thCarriers i ∅ }} :=
  main_lwp_of cbClaims.dec lab N _ lwp.WorldClaims.known_consistent
    (fun _ => lwp.WorldClaims.dec_label_known (Rank.le_refl _)) (task_knownAt N) k i

/-- **Stored natively, beside the cells.** At the invariant state of the world, an invariant
stored natively (`Stored.native`, by its rank) holds the handle of a cell. -/
theorem handle_inv_alloc (N N' : Namespace) (l : Loc) (E : CoPset) :
    Mask.invL N (lab l) ⊢ |={E}=> Lantana.inv N' (Mask.invL (PROP := IProp cbW) N (lab l)) := by
  iintro #H
  iapply Lantana.inv_alloc N' E _ $$ H

end Here

/-- The empty heap. -/
abbrev σ0 : State := ⟨∅⟩

/-- **Safety of the callback at a rank of the tower.** In every fair behavior from the program
alone, no thread is ever stuck, and the main thread, once it has returned, has returned `()`. -/
theorem safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    safetyIris 0 (fun _ v => v = .lit .unit) τ := by
  refine lwp_adequacy_safety_dec_late (GF := cbW) σ0 [main k] 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by simp) ?_
  intro _ _
  imod heapState_init (PROP := IProp cbW) σ0 [main k] with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS cbW.I cbW.G := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists inferInstance
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ v => iprop(⌜v = .lit .unit⌝))
  isplit
  · ipureintro
    exact fun _ => .rfl
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 [main k] $$ HG
  rw [show List.range [main k].length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ [HT HB]
  · iapply main_lwp (nroot.@"cell") k 0
    iframe
  iintro %v ⟨%hv, -, -⟩
  imod Th.terminate ⊤ 0 $$ HA HK with #Hd
  imodintro
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    exact hv

/--
info: 'LantanaTest.Foundations.CallbackTower.safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety

end LantanaTest.Foundations.CallbackTower
