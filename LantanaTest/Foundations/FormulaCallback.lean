/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Callback
public import Lantana.ProgramLogic.Combined.Formula
public import Lantana.BaseLogic.Ranks
public import Lantana.HeapLang.Ranks
public import Lantana.Trace.Ranks
public import Lantana.HeapLang.Examples.World

/-! # The reentrant callback at a world of formulas

The callback of `LantanaTest/Foundations/Callback.lean` at the world `fW` of the cameras of the
examples whose names are the formulas of the connectives, read by the level `level` of the least
rank (`Formula.logicLevel`). A call is the live claim `key c`, whose pre- and postcondition are
native codes; the cell is a code (`cellCode`), which means the cell at the knowledge read along
the keys, and is stored under its formula (`lab`). The calls of the task of a cell are known from
the handle of the cell (`task_knownAt`), by coinduction along the keys, and the program runs at
the invariant state of the world, the decoder at what is known (`main_lwp`, `main_live`); the
closed theorems are those of `LantanaTest/Foundations/CallbackTower.lean` (`safety`, `liveness`,
`liveness_safety`). -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.FormulaCallback

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang Lantana.HeapLang.Examples NoStepIndex
open LantanaTest.Foundations.Callback
open NoStepIndex.Formula (Encoded)

/-- The world: the cameras of the examples, with the formulas of the connectives as names. -/
abbrev fW : WorldSig.{1} := WorldSig.formulas (exG Empty) Exp Val Formula.logicSig

/-- The level of the formulas of the least rank. -/
abbrev level := Formula.logicLevel (exG Empty) Exp Val (Rank.zero : fW.I)

section Here
variable [ModelGS Empty fW] [HeapGS fW] {s : Stuckness}

/-- The key of a call: the live claim of its expression at the full mask, whose pre- and
postcondition are those of `tasks`, as native codes. -/
def key (c : Call) :=
  Formula.liveClaim level ⊤ ⟨c.expr, rfl⟩
    (fun i => Encoded.native iprop(threadExpr i c.ctx c.expr ∗ thCarriers i c.bill ∗
      Obl.fuels c.bill ((cost c.arg : Nat) : Measure)) HasRank.fits)
    (fun i v => Encoded.native
      iprop(⌜v = .lit .unit⌝ ∗ threadExpr i c.ctx (.val v) ∗ thCarriers i c.bill) HasRank.fits)

/-- The code of the cell `l`: it holds a task, each call of which is held along the keys. -/
def cellCode (l : Loc) : Encoded level :=
  (Formula.existsSmall fun t : Val => (Encoded.native iprop(l ↦ some t) HasRank.fits).sep
    (Formula.forallSmall fun n : Int => Formula.forallSmall fun C : List ECtxItem =>
      Formula.forallSmall fun B : OblIds => Encoded.call (key ⟨t, n, C, B⟩)).box).stated
    fun G => cell (fun c => G (key c)) l

/-- The cell `l` is stored under its formula, at the least rank. -/
abbrev lab (l : Loc) : fW.Labels := fW.label Rank.zero (cellCode l).form

/-- The calls of tasks at the knowledge `G` of the level: at the decoder of the world at `G`. -/
abbrev tasksAt (G : Formula.ClaimAt (exG Empty) Exp Val Formula.logicSig Rank.zero → IProp fW) :=
  tasks (fun _ => (Formula.worldClaims level).dec G)

/-- The calls of tasks are the claims of the level read along the keys. -/
theorem along (G : Formula.ClaimAt (exG Empty) Exp Val Formula.logicSig Rank.zero → IProp fW) :
    (tasksAt G).Along (Formula.worldClaims level).family key G :=
  Formula.along_liveClaim (tasksAt G) (fun _ => ⊤) (fun c => ⟨c.expr, rfl⟩) _ _ G

/-- The handle of a cell fits at the successor of the least rank. -/
theorem fits_handle (N : Namespace) (c : Call) :
    Fits (Rank.succ Rank.zero) (handle lab N c : IProp fW) :=
  Fits.exists fun _ => (HasRank.fits_of_le (Rank.zero_le _)).sep HasRank.fits

/-- The invariant state of the world: the decoder at what is known. -/
instance invGS : InvGS fW := Formula.invGS level .NotStuck ∅

/-- **A call of the task of a cell is known** from the handle of the cell. -/
theorem task_knownAt (N : Namespace) (c : Call) :
    handle lab N c ⊢ Formula.known level s ∅ (key c) :=
  Formula.known_coind_key level key (fits_handle N) (fun G hG hX c =>
    (task_valid (fun _ => (Formula.worldClaims level).dec G) lab N (fun c => G (key c))
      (fun l => Formula.dec_code_of_global level hG (cellCode l)) hX c).trans
      ((along G).valid c)) c

/-- **The program runs** at the invariant state of the world. -/
theorem main_lwp (N : Namespace) (k : Int) (i : ThreadId) :
    (threadExpr i [] (main k) : IProp fW) ∗ thCarriers i ∅ ⊢
      lWP (main k) @ i; ⊤ {{ v, ⌜v = .lit .unit⌝ ∗ threadExpr i [] (.val v) ∗
        thCarriers i ∅ }} :=
  main_lwp_of _ lab N _ ((along _).consistent lwp.WorldClaims.known_consistent)
    (fun l => Formula.dec_code_known level (cellCode l)) (task_knownAt N) k i

/-- **The program terminates** at the invariant state of the world, the main thread's commitment
to return stored natively. -/
theorem main_live (N : Namespace) (k : Int) (i : ThreadId) :
    (threadExpr i [] (main k) : IProp fW) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ o, returnRes i o ∗ (returnRes i o -∗ |={⊤}=>m
        lWP (main k) @ i; ⊤ {{ lwp.liftTerm i fun _ v => iprop(⌜v = .lit .unit⌝) }}) :=
  main_live_of _ lab N _ ((along _).consistent lwp.WorldClaims.known_consistent)
    (fun l => Formula.dec_code_known level (cellCode l)) (task_knownAt N) k i _
    (fun _ => inferInstance)

/-- **Stored natively, beside the cells.** At the invariant state of the world, an invariant
stored natively holds the handle of a cell. -/
theorem handle_inv_alloc (N N' : Namespace) (l : Loc) (E : CoPset) :
    (Mask.invL N (lab l) : IProp fW) ⊢
      |={E}=> Lantana.inv N' (Mask.invL N (lab l) : IProp fW) := by
  iintro #H
  iapply Lantana.inv_alloc N' E _ $$ H

/-- **Stored under its formula.** At the invariant state of the world, the cell `l` at what is
known is stored under the formula of its code. -/
theorem cell_inv_alloc (N : Namespace) (l : Loc) (E : CoPset) :
    (cellCode l).pred (Formula.known level .NotStuck ∅) ⊢
      |={E}=> Lantana.inv N ((cellCode l).pred (Formula.known level .NotStuck ∅)) := by
  iintro H
  iapply Lantana.inv_alloc N E _ $$ H

end Here

/-- The empty heap. -/
abbrev σ0 : State := ⟨∅⟩

/-- **Safety of the callback at a world of formulas.** In every fair behavior from the program
alone, no thread is ever stuck, and the main thread, once it has returned, has returned `()`. -/
theorem safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    safetyIris 0 (fun _ v => v = .lit .unit) τ := by
  refine lwp_adequacy_safety_dec_late (GF := fW) σ0 [main k] 0 _ τ hbeh hfair
    (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit (by simp) ?_
  intro _ _
  imod heapState_init σ0 [main k] with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS fW := { toTemporalGS := ‹_›, toHeapStateGS := hs }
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
info: 'LantanaTest.Foundations.FormulaCallback.safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms safety

/-- **Liveness of the callback at a world of formulas.** In every fair behavior from the program
alone, the main thread returns `()`. -/
theorem liveness (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    returnsUnit 0 τ := by
  refine lwp_adequacy_temporal_dec_late (GF := fW) σ0 [main k] (returnsUnit 0) _ (fun _ h => h)
    τ hbeh hfair (Fairness.Assumptions.hold_empty (τ.map EventCfg.cfg)) hpos hinit ?_
  intro _ _
  imod heapState_init σ0 [main k] with ⟨%hs, Hσ, -, -, HT⟩
  letI : HeapGS fW := { toTemporalGS := ‹_›, toHeapStateGS := hs }
  imodintro
  iexists inferInstance
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ v => iprop(⌜v = .lit .unit⌝))
  isplitl [Hσ]
  · iexact Hσ
  iintro HG -
  ihave HG := init_threads σ0 [main k] $$ HG
  rw [show List.range [main k].length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HG with ⟨HA, HK, HB⟩
  ihave HT := BigSepL.bigSepL_singleton.mp $$ HT
  imod main_live (nroot.@"cell") k 0 $$ HT HA HK HB with ⟨%o, HP, Hwp⟩
  imodintro
  iexists _, ⟨returnRes 0 o, HasRank.fits⟩
  iframe HP
  isplitr
  · iapply guarAt_returnRes 0 o (Rank.lt_succ _)
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  iapply BigSepL.bigSepL_singleton.mpr
  iexact Hwp

/--
info: 'LantanaTest.Foundations.FormulaCallback.liveness' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness

/-- **Liveness and safety of the callback at a world of formulas**, over the same fair
behaviors. -/
theorem liveness_safety (k : Int) (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([main k], σ0)) :
    returnsUnit 0 τ ∧ safetyIris 0 (fun _ v => v = .lit .unit) τ :=
  ⟨liveness k τ hbeh hfair hpos hinit, safety k τ hbeh hfair hpos hinit⟩

/--
info: 'LantanaTest.Foundations.FormulaCallback.liveness_safety' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liveness_safety

end LantanaTest.Foundations.FormulaCallback
