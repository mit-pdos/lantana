/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Callback
public import LantanaTest.Foundations.ClaimsTower
public import Lantana.ProgramLogic.Combined.Claims
public import Lantana.BaseLogic.Ranks.Logic
public import Lantana.BaseLogic.Ranks.Level
public import Lantana.BaseLogic.Ranks.Mask.Invariants
public import Lantana.BaseLogic.Ranks.Ghost.Lib.GenHeap
public import Lantana.HeapLang.Examples.Cameras
public import Lantana.Trace.Adequacy.Safety

/-! # The reentrant callback at a rank of the tower

The callback of `LantanaTest/Foundations/Callback.lean` in a tower world (`cbW`) whose application
labels are the cells (`CellU`), over the cameras of the examples. A cell is stored under the
least rank (`lab`); the decoder at a knowledge floors the cell at the successor `b` of that rank
(`towerDec`, by `floorInvGS`), and the calls are at the rank `b` (`atLevel`). The calls of the
task of a cell are known at `b` from the handle of the cell (`task_knownAt`, by
`lwp.Claims.knownAt_coind`), and the program runs at the decoder at what is known there
(`main_lwp`, by `lwp.Claims.knownAt_consistent` and `lwp.Claims.AtLevel.dec_knownAt`). Beside the
cells, the same world stores invariants natively (`handle_inv_alloc`). The closed theorem
(`safety`, by `lwp_adequacy_safety_dec_late`) allocates the state's ghost names, then chooses the
decoder at what is known at `b`; it is the safety of the program. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.CallbackTower

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang Lantana.HeapLang.Examples NoStepIndex
open LantanaTest.Foundations.Callback

/-- The application labels, at every rank: the cells. -/
abbrev CellU : Type 2 → Type 2 := fun _ => ULift.{2} Loc

/-- The world: the ranks `Ordinals.Ordinal.{1}`, the cameras of the examples, the registry of
invariants and the cells as application labels. -/
def cbW : WorldSig.{2} where
  I := Ordinals.Ordinal.{1}
  G := exG Empty
  F := Over CellU RegF
  U := CellU

instance : TemporalGpreS Empty Exp State Empty cbW.I cbW.G :=
  inferInstanceAs (TemporalGpreS Empty Exp State Empty Ordinals.Ordinal.{1} (exG Empty))

instance : HeapStateGpreS cbW.G := inferInstanceAs (HeapStateGpreS (exG Empty))

/-- The labels of the world. -/
abbrev TLab : Type _ := Label cbW.I (GRes cbW.G) cbW.F cbW.U

/-- The cell `l` is stored under the least rank. -/
abbrev lab (l : Loc) : TLab := ⟨Rank.zero, .inr ⟨l⟩⟩

/-- The rank of the calls: the successor of the rank of the cells. -/
abbrev b : cbW.I := Rank.succ Rank.zero

/-- The handle of an invariant has the successor of the rank of its label. -/
instance hasRank_invL (N : Namespace) (c : TLab) :
    HasRank (Mask.invL (PROP := IProp cbW) N c) (Rank.succ c.1) :=
  ⟨fits_invL N c⟩

/-- The handle of a cell fits at `b`. -/
theorem fits_handle (N : Namespace) (c : Call) : Fits b (handle (PROP := IProp cbW) lab N c) :=
  Fits.exists fun l => (HasRank.fits_of_le (Rank.zero_le _)).sep (fits_invL N (lab l))

section Here
variable [ModelGS Empty cbW.G] [HeapGS cbW.I cbW.G] {s : Stuckness}

/-- The body of a label at a knowledge: its cell. -/
abbrev towerBody (G : Call → IProp cbW) (r : cbW.I)
    (u : cbW.U (Carrier (GRes cbW.G) cbW.F r)) : IProp cbW :=
  cell G u.down

/-- The decoder at a knowledge: the floored interpretation of the cells. -/
abbrev towerDec (G : Call → IProp cbW) : DecGS (IProp cbW) TLab :=
  (floorInvGS towerBody G).toDecGS

omit [ModelGS Empty cbW.G] in
/-- A cell at a knowledge that fits at `b` fits at `b`. -/
theorem fits_cell {G : Call → IProp cbW} (hG : FitsAll b G) (l : Loc) : Fits b (cell G l) := by
  unfold cell
  exact Fits.exists fun _ => (HasRank.fits_of_le (Rank.zero_le _)).sep
    (Fits.forall fun _ => Fits.forall fun _ => Fits.forall fun _ => hG _).intuitionistically

/-- The calls are at the rank `b`. -/
def atLevel : (tasks towerDec).AtLevel b where
  body := towerBody
  dec_eq _ := rfl
  fits_body _ hG _ u := fits_cell hG u.down

/-- **A call of the task of a cell is known at the rank `b`** from the handle of the cell. -/
theorem task_knownAt (N : Namespace) (c : Call) :
    handle lab N c ⊢ (tasks towerDec).knownAt b s ∅ c :=
  lwp.Claims.knownAt_coind (fits_handle N) (fun G hG hX c => task_valid towerDec lab N G
    (fun _ => atLevel.dec_of_fits (lwp.Claims.fits_generated_validAt hG) (Rank.le_refl _)) hX c) c

/-- **The program runs at the rank `b`**, at the decoder at what is known there. -/
theorem main_lwp (N : Namespace) (k : Int) (i : ThreadId) :
    letI := towerDec ((tasks towerDec).knownAt b s ∅)
    threadExpr (PROP := IProp cbW) i [] (main k) ∗ thCarriers i ∅ ⊢
      lWP (main k) @ s; i; ⊤ {{ v, ⌜v = .lit .unit⌝ ∗ threadExpr i [] (.val v) ∗
        thCarriers i ∅ }} :=
  main_lwp_of towerDec lab N _ lwp.Claims.knownAt_consistent
    (fun _ => atLevel.dec_knownAt (Rank.le_refl _)) (task_knownAt N) k i

/-- **Stored natively, beside the cells.** In the same world and at the decoder at what is known
at `b`, an invariant stored natively (`Stored.native`, by its rank) holds the handle of a cell. -/
theorem handle_inv_alloc (N N' : Namespace) (l : Loc) (E : CoPset) :
    letI : InvGS cbW := floorInvGS towerBody ((tasks towerDec).knownAt b s ∅)
    Mask.invL N (lab l) ⊢ |={E}=> Lantana.inv N' (Mask.invL (PROP := IProp cbW) N (lab l)) := by
  letI : InvGS cbW := floorInvGS towerBody ((tasks towerDec).knownAt b s ∅)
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
  refine lwp_adequacy_safety_dec_late (PROP := IProp cbW) (Lv := cbW.I) σ0 [main k] 0 _ τ
    hbeh hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by simp) ?_
  intro _ _
  imod heapState_init (PROP := IProp cbW) σ0 [main k] with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS cbW.I cbW.G := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  letI : DecGS (IProp cbW) TLab := towerDec ((tasks towerDec).knownAt b .NotStuck ∅)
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
