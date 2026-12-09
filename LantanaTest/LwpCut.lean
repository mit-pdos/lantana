/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Cut
public import Lantana.Trace.TemporalFormula
public import Lantana.HeapLang.Examples.Flag

/-! Tests for the weakest precondition over a cut (`Lantana/ProgramLogic/Cut.lean`): the temporal
layer inside `lwpCut` is `emp` although the registry is a global instance; the rules of `lWP`
over a cut, entered by hand and by `lwp_cut`, checked by the kernel; a HeapLang load that opens
an invariant below the cut; the rank of a stored specification, found by instance search under
binders, stored in an `inv` and an `alwaysI` and taken out; `Flag.set_spec` stored as a task. -/

public section

namespace LantanaTest.LwpCut

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex
open Iris.ProgramLogic (Language EvContext fill)

section Generic

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [Fairness.Assumptions Idx Expr State] [Crash Expr State Event Val]
  [M : ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
variable {b : GF.I} {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
  {Φ Ψ : Val → IProp GF}

/-- The temporal layer inside `lwpCut` is `emp`, not the global `regTemporalInterp`. -/
theorem layer_emp (v : Val) :
    lwpCut b s i E (v : Expr) Φ ⊢
      ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr),
      historyInterp h n σ tp -∗
      (letI := M.cut b; mupdFancy E E n iprop((historyInterp h n σ tp ∗ emp) ∗ Φ v)) := by
  refine lwpCut_unfold.1.trans ?_
  letI := M.cut b
  letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
  rw [lwp.pre_of_toVal_some (Iris.ProgramLogic.ToVal.toVal_coe v)]
  unfold mupd historyTInterp
  iintro H %h %n %σ %tp Hh
  iapply H
  iframe
  iapply (show iprop(emp) ⊢ temporalInterp Expr State Event from .rfl)
  iempintro

/-- Entering the cut by hand: the equation, then the cut's model and the empty layer as local
instances (both are needed: without the second, a rule takes the global registry). -/
theorem value_by_hand (v : Val) : Φ v ⊢ lwpCut b s i E (v : Expr) Φ := by
  rw [lwpCut_eq]
  letI := M.cut b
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
    (letI := M.cut b; iprop(|={E}=> P)) ∗ (P -∗ lwpCut b s i E e Φ) ⊢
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

variable {GF : WorldSig} {Idx : Type} [M : ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]

instance forkPostRank : ForkPostRank Exp State Empty Val GF := ⟨fun _ _ => ⟨fits_true _⟩⟩

/-- A load from a location that an invariant of rank zero, below the cut, keeps at `0`; the
carriers and fuels are those of the cut's model. -/
theorem load_cut (b : GF.I) (hb : Rank.zero < b) (N : Namespace) (l : Loc) (i : ThreadId)
    (C : List ECtxItem) (G : OblIds) :
    inv N (l ↦ some hl_val(#0)) ∗ threadExpr i C hl(!#l) ∗
      (letI := M.cut b; iprop(thCarriers i G ∗ Obl.fuels G ((1 : Nat) : Measure))) ⊢
      lwpCut b .NotStuck i ⊤ hl(!#l)
        (fun v => iprop(⌜v = hl_val(#0)⌝ ∗ threadExpr i C hl(&v))) := by
  iintro ⟨#Hinv, HT, HG, HF⟩
  lwp_cut
  haveI := InDomain.cut_of_lt M.toInvGS hb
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

`Flag.set_spec` over the cut at `b`, above the ranks zero and one that it opens; its pre- and
postconditions are those of the cut's model. -/

section Flag

open Lantana.HeapLang.Examples.Flag

/-- The precondition of `set` over the cut at `b`. -/
noncomputable def setPre (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer)
    (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds) (C : List ECtxItem) : IProp GF :=
  letI := M.cut b
  iprop(threadExpr i C hl(v(&set) #l) ∗ thCarriers i G ∗ ([∗set] g ∈ G, Obl.fuel g 0 μ) ∗
    Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ)

/-- The postcondition of `set` over the cut at `b`. -/
noncomputable def setPost (b : GF.I) (k : OblId) (i : ThreadId) (G : OblIds)
    (p : Parent) (K : OblIds) (C : List ECtxItem) (v : Val) : IProp GF :=
  letI := M.cut b
  iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C hl(#()) ∗ thCarriers i G ∗ Par.kids p (K.erase k) ∗
    Obl.discharged k)

theorem set_task (b : GF.I) (h0 : Rank.zero < b) (h1 : Rank.succ Rank.zero < b) :
    ∃ μ : Measure, ∀ (l : Loc) (k : OblId) (ℓ : Layer) (i : ThreadId) (G : OblIds) (p : Parent)
      (K : OblIds) (C : List ECtxItem),
      ⊢@{IProp GF} □ (setPre b μ l k ℓ i G p K C -∗
        lwpCut b .NotStuck i ⊤ hl(v(&set) #l) (setPost b k i G p K C)) := by
  obtain ⟨μ, hs⟩ := (letI := M.cut b
    letI := TemporalInterp.empty (Expr := Exp) (State := State) (Event := Empty) (GF := GF)
    haveI := InDomain.cut_of_lt M.toInvGS h0
    haveI := InDomain.cut_of_lt M.toInvGS h1
    set_spec (GF := GF))
  refine ⟨μ, fun l k ℓ i G p K C => ?_⟩
  unfold setPre setPost
  iintro !> ⟨HT, HG, HF, HK, %hk, Hkk, HU, Hf⟩
  lwp_cut
  iapply hs i l G p K k ℓ C $$ [HT HG HF HK Hkk HU Hf]
  · iframe
    ipureintro
    exact hk
  iintro ⟨HT, HG, HK, Hd⟩
  iframe
  ipureintro
  rfl

instance setPost_hasRank (b : GF.I) (k : OblId) (i : ThreadId) (G : OblIds) (p : Parent)
    (K : OblIds) (C : List ECtxItem) (v : Val) :
    HasRank (setPost b k i G p K C v) Rank.zero := by
  unfold setPost; infer_instance

/-- The cut's model is a local instance for the search: under the binder of the big
separating conjunction the search would otherwise take the ambient model. -/
instance setPre_hasRank (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer)
    (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds) (C : List ECtxItem) :
    HasRank (setPre b μ l k ℓ i G p K C) (Rank.succ (Rank.succ Rank.zero)) := by
  unfold setPre; letI := M.cut b; infer_instance

example (b : GF.I) (μ : Measure) (l : Loc) (k : OblId) (ℓ : Layer) :
    HasRank iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K : OblIds) (C : List ECtxItem),
      □ (setPre b μ l k ℓ i G p K C -∗
        lwpCut b .NotStuck i ⊤ hl(v(&set) #l) (setPost b k i G p K C)))
      (Rank.max (Rank.succ (Rank.succ Rank.zero)) b) :=
  inferInstance

/--
info: 'LantanaTest.LwpCut.set_task' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms set_task

end Flag

end HeapLang

end LantanaTest.LwpCut

end
