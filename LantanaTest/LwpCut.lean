/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.CutLift
public import Lantana.Trace.TemporalFormula
public import Lantana.HeapLang.Examples.Flag

/-! Tests for the weakest precondition over a cut (`Lantana/ProgramLogic/Cut.lean`): the temporal
layer inside `lwpCut` is `emp` although the registry is a global instance; the rules of `lWP`
over a cut, entered by hand and by `lwp_cut`, checked by the kernel; a HeapLang load that opens
an invariant below the cut; the rank of a stored specification, found by instance search under
binders, stored in an `inv` and an `alwaysI` and taken out; `Flag.set_spec` as a task over a
cut on a flag made at the full domain, stored in an invariant, taken out and run. -/

public section

namespace LantanaTest.LwpCut

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex
open Iris.ProgramLogic (Language EvContext fill)

section Generic

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [Fairness.Assumptions Idx Expr State] [Crash Expr State Event Val]
  [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
variable {b : GF.I} {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
  {Φ Ψ : Val → IProp GF}

/-- The temporal layer inside `lwpCut` is `emp`, not the global `regTemporalInterp`. -/
theorem layer_emp (v : Val) :
    lwpCut b s i E (v : Expr) Φ ⊢
      ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗
      (letI := InvDomain.cut b; mupdFancy E E n iprop((historyInterp h n σ tp ∗ emp) ∗ Φ v)) := by
  refine lwpCut_unfold.1.trans ?_
  letI : InvDomain GF := InvDomain.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  rw [lwp.pre_of_toVal_some (Iris.ProgramLogic.ToVal.toVal_coe v)]
  unfold mupd historyTInterp
  iintro H %h %n %σ %tp Hh
  iapply H
  iframe
  iapply (show iprop(emp) ⊢ temporalInterp Expr State Event from .rfl)
  iempintro

/-- Entering the cut by hand: the equation, then the cut domain and the empty layer as
local instances (both are needed: without the second, a rule takes the global registry). -/
theorem value_by_hand (v : Val) : Φ v ⊢ lwpCut b s i E (v : Expr) Φ := by
  rw [lwpCut_eq]
  letI : InvDomain GF := InvDomain.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  iintro H
  iapply lwp_value'
  iexact H

theorem value_tac (v : Val) : Φ v ⊢ lwpCut b s i E (v : Expr) Φ := by
  iintro H
  lwp_cut
  iapply lwp_value'
  iexact H

/-- A hypothesis that is the goal's judgment is unfolded with it. -/
theorem imod_tac (P : IProp GF) :
    (letI := InvDomain.cut b; iprop(|={E}=> P)) ∗ (P -∗ lwpCut b s i E e Φ) ⊢
      lwpCut b s i E e Φ := by
  iintro ⟨HP, H⟩
  lwp_cut
  imod HP
  iapply H $$ HP

/-- Another judgment over the same cut is used as it is. -/
theorem bind_tac (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lwpCut b s i E e (fun v => lwpCut b s i E (fill K ((v : Val) : Expr)) Φ) ⊢
      lwpCut b s i E (fill K e) Φ := by
  iintro H
  lwp_cut
  iapply lwp_bind K $$ H

example : lwpCut b s i E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ lwpCut b s i E e Ψ := by
  iintro ⟨H, HΦ⟩
  iapply lwpCut_wand $$ H HΦ

/--
info: 'LantanaTest.LwpCut.layer_emp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms layer_emp

/--
info: 'LantanaTest.LwpCut.imod_tac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms imod_tac

/--
info: 'LantanaTest.LwpCut.bind_tac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bind_tac

end Generic

section HeapLang

open Lantana.HeapLang

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

omit [InvDomain GF] in
/-- A load from a location that an invariant of rank zero, below the cut, keeps at `0`. -/
theorem load_cut (b : GF.I) (hb : Rank.zero < b) (N : Namespace) (l : Loc) (i : ThreadId)
    (C : List ECtxItem) (G : OblIds) :
    inv N (l ↦ some hl_val(#0)) ∗ threadExpr i C hl(!#l) ∗ thCarriers i G ∗
      Obl.fuels G ((1 : Nat) : Measure) ⊢
      lwpCut b .NotStuck i ⊤ hl(!#l)
        (fun v => iprop(⌜v = hl_val(#0)⌝ ∗ threadExpr i C hl(&v))) := by
  iintro ⟨#Hinv, HT, HG, HF⟩
  lwp_cut
  haveI := InDomain.cut_of_lt hb
  iinv Hinv with Hl
  iapply lwp_load l (DFrac.own 1) hl_val(#0) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, -, Hl⟩
  imodintro
  iframe Hl HT
  ipureintro
  rfl

/--
info: 'LantanaTest.LwpCut.load_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms load_cut

/-! ## A stored specification -/

variable {b r q : GF.I} (e : Exp) (P : IProp GF) (Q : Val → IProp GF) [HasRank P r]
  [∀ v, HasRank (Q v) q]

/-- `P` gives the judgment over the cut at `b`, for every thread and context. -/
noncomputable def spec (b : GF.I) (e : Exp) (P : IProp GF) (Q : Val → IProp GF) : IProp GF :=
  iprop(∀ (i : ThreadId) (C : List ECtxItem), □ (threadExpr i C e ∗ thCarriers i ∅ ∗ P -∗
    lwpCut b .NotStuck i ⊤ e fun v => iprop(threadExpr i C (.val v) ∗ Q v)))

/-- The rank is found under the binders over the thread and the context. -/
instance spec_hasRank : HasRank (spec b e P Q) (Rank.max r (Rank.max b q)) := by
  unfold spec; infer_instance

instance spec_persistent : Persistent (spec b e P Q) := by
  unfold spec; infer_instance

example (i : ThreadId) :
    HasRank iprop(□ (P -∗ lwpCut b .NotStuck i ⊤ e Q)) (Rank.max r (Rank.max b q)) :=
  inferInstance

example (N : Namespace) :
    HasRank (inv N (spec b e P Q)) (Rank.succ (Rank.max r (Rank.max b q))) :=
  inferInstance

/-- Stored in an invariant and taken out over the whole domain. -/
theorem spec_inv [FullDomain GF] (N : Namespace) (i : ThreadId) (C : List ECtxItem) :
    inv N (spec b e P Q) ∗ threadExpr i C e ∗ thCarriers i ∅ ∗ P ⊢
      |={⊤}=> lwpCut b .NotStuck i ⊤ e (fun v => iprop(threadExpr i C (.val v) ∗ Q v)) := by
  iintro ⟨#Hinv, HT, HG, HP⟩
  iinv Hinv with #H Hclose
  imod Hclose $$ H
  imodintro
  iunfold spec at H
  iapply H $$ %i %C
  iframe

/-- Stored in an always formula and taken out over the whole domain. -/
theorem spec_alwaysI [FullDomain GF] (N : Namespace) (i : ThreadId) (C : List ECtxItem) :
    alwaysI N (spec b e P Q) ∗ threadExpr i C e ∗ thCarriers i ∅ ∗ P ⊢
      |={⊤}=> lwpCut b .NotStuck i ⊤ e (fun v => iprop(threadExpr i C (.val v) ∗ Q v)) := by
  iintro ⟨#Hinv, HT, HG, HP⟩
  iinv Hinv with #H Hclose
  imod Hclose $$ H
  imodintro
  iunfold spec at H
  iapply H $$ %i %C
  iframe

/-! ## A task that sets a flag

`Flag.set_spec` over the cut at `b`, above the ranks zero and one that it opens; the forest
predicates and the flag (`flagTk`, `isFlag`) are written as outside the cut, and the rank of the
task is found under the binders. A flag made by `Flag.init_spec` at the full domain is given to
the task, which is stored in an invariant, taken out and run over the whole domain. -/

section Flag

open Lantana.HeapLang.Examples.Flag

/-- `set` on the flag `l` as a task over the cut at `b`. -/
noncomputable def setTask (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer) :
    IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds) (C : List ECtxItem),
    □ (threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗
        Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ -∗
      lwpCut b .NotStuck i ⊤ hl(v(&set) #l) fun v => iprop(⌜v = hl_val(#())⌝ ∗
        threadExpr i C hl(#()) ∗ thCarriers i G ∗ Par.kids p (K.erase k) ∗ Obl.discharged k)))

/-- The rank is found under the binders, the big separating conjunction included. -/
instance setTask_hasRank (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer) :
    HasRank (setTask b μ l k ℓ) (Rank.max (Rank.succ (Rank.succ Rank.zero)) b) := by
  unfold setTask; infer_instance

instance setTask_persistent (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer) :
    Persistent (setTask b μ l k ℓ) := by
  unfold setTask; infer_instance

omit [InvDomain GF] in
theorem set_task (b : GF.I) (h0 : Rank.zero < b) (h1 : Rank.succ Rank.zero < b) :
    ∃ μ : Measure, ∀ (l : Loc) (k : OblId) (ℓ : Layer), ⊢@{IProp GF} setTask b μ l k ℓ := by
  obtain ⟨μ, hs⟩ := (letI := InvDomain.cut b
    letI := TemporalInterp.empty (Expr := Exp) (State := State) (Event := Empty) (GF := GF)
    haveI := InDomain.cut_of_lt h0
    haveI := InDomain.cut_of_lt h1
    set_spec (GF := GF))
  refine ⟨μ, fun l k ℓ => ?_⟩
  unfold setTask
  iintro %i %G %p %K %C !> H
  lwp_cut
  iapply hs i l G p K k ℓ C $$ H
  iintro H
  iframe
  ipureintro
  rfl

/-- The task, stored in an invariant, is taken out and run with the receiver's postcondition. -/
theorem set_task_run [FullDomain GF] (N : Namespace) (b : GF.I) (μ : Measure) (l : Loc)
    (k : OblId) (ℓ : Layer) (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds)
    (C : List ECtxItem) (Φ : Val → IProp GF) :
    inv N (setTask b μ l k ℓ) ∗ threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗
      ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗
      isFlag l k ℓ ∗ (∀ v, ⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗ thCarriers i G ∗
        Par.kids p (K.erase k) ∗ Obl.discharged k -∗ Φ v) ⊢
      |={⊤}=> lWP hl(v(&set) #l) @ i {{ Φ }} := by
  iintro ⟨#Hinv, HT, HG, HF, HK, %hk, Hkk, Htk, Hf, HΦ⟩
  iinv Hinv with #H Hclose
  imod Hclose $$ H
  imodintro
  iunfold setTask at H
  iapply lwp_lift_cut_wand (FullDomain.cut_subset_dom b) $$ [HT HG HF HK Hkk Htk Hf] HΦ
  iapply H $$ %i %G %p %K %C
  iframe
  ipureintro
  exact hk

/-- The task is put in an invariant. -/
theorem set_task_alloc [FullDomain GF] (N : Namespace) (b : GF.I) (h0 : Rank.zero < b)
    (h1 : Rank.succ Rank.zero < b) :
    ∃ μ : Measure, ∀ (l : Loc) (k : OblId) (ℓ : Layer),
      ⊢@{IProp GF} |={⊤}=> inv N (setTask b μ l k ℓ) := by
  obtain ⟨μ, hs⟩ := set_task (GF := GF) b h0 h1
  refine ⟨μ, fun l k ℓ => ?_⟩
  iapply inv_alloc N ⊤ (setTask b μ l k ℓ)
  iapply hs l k ℓ

/-- `set (init ())`: the flag is made by `init` at the full domain, the task is stored in an
invariant, taken out and run on it. -/
theorem init_set_task [FullDomain GF] (N : Namespace) (b : GF.I) (h0 : Rank.zero < b)
    (h1 : Rank.succ Rank.zero < b) :
    ∃ μ : Measure, ∀ (i : ThreadId) (G : OblIds) (p : Parent) (K B : OblIds) (ℓ : Layer)
      (m : Measure),
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&set) (v(&init) #())) ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p B }}}
        hl(v(&set) (v(&init) #())) @ i
      l{{{ (k : OblId), RET hl_val(#()); threadExpr i [] hl(#()) ∗ thCarriers i G ∗
        Obl.fuel k ℓ m ∗ Obl.discharged k }}} := by
  obtain ⟨μi, hi⟩ := init_spec (GF := GF)
  obtain ⟨μs, hs⟩ := set_task_alloc (GF := GF) N b h0 h1
  refine ⟨μi + μs, fun i G p K B ℓ m => ?_⟩
  iintro %Φ !> ⟨HT, HG, HF, #HB, HK, Hb⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).mp $$ HF with ⟨HF, Hfs⟩
  lwp_bind hl(v(&init) #()) HT
  iapply hi i G p K B ℓ m _ $$ [HT HG HF HK Hb]
  · iframe
    iexact HB
  iintro %x %k ⟨HT, HG, -, HK, -, Hkk, Hf, Htk, #Hflag⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  ihave Hinv := hs x k ℓ
  imod Hinv with #Hinv
  iapply fupd_lwp
  iapply set_task_run N b μs x k ℓ i G p (K.insert k) []
  iframe Hinv HT HG Hfs HK Hkk Htk Hflag
  isplitr
  · ipureintro
    simp
  iintro %v ⟨%hv, HT, HG, -, Hd⟩
  subst hv
  iapply HΦ $$ %k
  iframe

/--
info: 'LantanaTest.LwpCut.set_task' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms set_task

/--
info: 'LantanaTest.LwpCut.set_task_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms set_task_run

/--
info: 'LantanaTest.LwpCut.init_set_task' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms init_set_task

end Flag

end HeapLang

end LantanaTest.LwpCut

end
