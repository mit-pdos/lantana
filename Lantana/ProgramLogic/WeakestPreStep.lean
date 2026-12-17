/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Based on Iris-Lean's `Iris.ProgramLogic.TotalWeakestPre` and `Iris.ProgramLogic.WeakestPre`,
whose headers read:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Marcelo Fornet, Zongyuan Liu (`TotalWeakestPre`); Fernando Leal (`WeakestPre`)
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.ProgramLogic.Fairness
public import Lantana.ProgramLogic.OblForestRules
public import Lantana.ProgramLogic.Notation

/-! # One step of the liveness weakest precondition

The ghost state of the judgment (`LantanaGS_gen`) and the parts of one step of `lWP`: an update
of the thread (`lwp.mupdAt`), a model update that may read the pool in which the thread runs,
and one step of the program in phases (`lwp.step`); `lwp.pre` is the postcondition of a value
or a step. Both are monotone, absorb the updates of the thread and bind evaluation contexts.
See `docs/program-logic.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice

universe u

/-- The ghost state of the program logic: the temporal layer, the state interpretation (which
receives the events so far), and the postcondition of forked threads. -/
class LantanaGS_gen (Expr : Type) (State : Type) (Event Val : outParam Type)
    (Lv : outParam (Type u)) (PROP : Type _) {G : outParam GSig} [GhostG PROP G]
    [Language Expr State Event Val] [Crash Expr State Event Val]
    extends toTemporalGS : TemporalGS_gen Expr State Event Lv G,
      toStateInterp : StateInterp_gen Expr State Event PROP where
  /-- The postcondition of a forked thread. -/
  forkPost : ThreadId → Val → PROP

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

/-! ### The update of a thread -/

/-- A model update that thread `i` may do while it runs `e`, at the mask `E`: it is handed the
history and temporal interpretation of a pool in which `i` runs `e` in an evaluation context, and
returns it. A model update `|={E}=>m X` is one that does not look at the thread
(`lwp.mupd_mupdAt`); custody of the state interpretation is one that does
(`lwp.mupdAt_of_stateInterp`). -/
def lwp.mupdAt (i : ThreadId) (E : CoPset) (e : Expr) (X : PROP) : PROP :=
  iprop(∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr), ⌜Language.Context (fill (Expr := Expr) K)⌝ →
    ⌜tp[i]? = some (fill K e)⌝ →
    historyTInterp h n σ tp -∗ mupdFancy E E n iprop(historyTInterp h n σ tp ∗ X))

section mupdAt

variable {s : Stuckness} {i : ThreadId} {E E' : CoPset} {e : Expr} {X Y R : PROP}

theorem lwp.mupdAt_wand :
    (X -∗ Y) ⊢ lwp.mupdAt i E e X -∗ lwp.mupdAt i E e Y := by
  unfold lwp.mupdAt mupdFancy
  iintro HXY H %K %h %n %σ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ %tp %hK %hi Hσ with H
  imodintro
  iapply mupdBase_wand $$ [HXY] H
  iintro H
  imod H with ⟨Hσ, HX⟩
  imodintro
  iframe Hσ
  iapply HXY $$ HX

theorem lwp.mupdAt_mono (h : X ⊢ Y) :
    lwp.mupdAt i E e X ⊢ lwp.mupdAt i E e Y :=
  (sep_emp.2.trans (sep_mono_right (wand_intro (emp_sep.1.trans h)))).trans
    (sep_comm.1.trans (wand_elim lwp.mupdAt_wand))

theorem lwp.mupdAt_frame_right :
    lwp.mupdAt i E e X ∗ R ⊢ lwp.mupdAt i E e iprop(X ∗ R) := by
  iintro ⟨H, HR⟩
  iapply lwp.mupdAt_wand $$ [HR] H
  iintro HX
  iframe

/-- A model update is an update of any thread. -/
theorem lwp.mupd_mupdAt : (|={E}=>m X) ⊢ lwp.mupdAt i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ %tp %_ %_ Hσ
  iapply mupd_elim $$ H Hσ

theorem lwp.mupdAt_intro : X ⊢ lwp.mupdAt i E e X :=
  mupd_intro.trans lwp.mupd_mupdAt

theorem lwp.mupdAt_trans :
    lwp.mupdAt i E e (lwp.mupdAt i E e X) ⊢
      lwp.mupdAt i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ %tp %hK %hi Hσ with H
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hσ, H⟩
  iapply H $$ %K %h %n %σ %tp %hK %hi Hσ

theorem lwp.mupdAt_idem :
    lwp.mupdAt i E e (lwp.mupdAt i E e X) ⊣⊢
      lwp.mupdAt i E e X :=
  ⟨lwp.mupdAt_trans, lwp.mupdAt_intro⟩

/-- A model update in front of an update of a thread is absorbed. -/
theorem lwp.mupd_mupdAt_elim :
    (|={E}=>m lwp.mupdAt i E e X) ⊢ lwp.mupdAt i E e X :=
  lwp.mupd_mupdAt.trans lwp.mupdAt_trans

theorem lwp.mupdAt_mask_mono (hE : E' ⊆ E) :
    lwp.mupdAt i E' e X ⊢ lwp.mupdAt i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ %tp %hK %hi Hσ
  imod fupd_mask_subseteq hE with Hclose
  imod H $$ %K %h %n %σ %tp %hK %hi Hσ with H
  imodintro
  iapply mupdBase_wand $$ [Hclose] H
  iintro H
  imod H with H
  imod Hclose
  imodintro
  iexact H

/-- An update of a thread at `e` is one at `e` in an evaluation context. -/
theorem lwp.mupdAt_fill (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lwp.mupdAt i E e X ⊢ lwp.mupdAt i E (fill K e) X := by
  unfold lwp.mupdAt
  iintro H %K₁ %h %n %σ %tp %hK₁ %hi Hσ
  rw [EvContext.fill_comp] at hi
  iapply H $$ %(EvContextOps.comp K₁ K) %h %n %σ %tp %(Language.Context.fillComp K₁ K) %hi Hσ

/-- Custody of the state interpretation: an update of thread `i` at `e` from a base model update
at the current position that is handed the state interpretation, at the current state, events so
far and pool, in which `i` runs `e`, and returns it at the mask `E'`, then a model update from `E'`
back to `E`. -/
theorem lwp.mupdAt_of_stateInterp :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m X) ⊢ lwp.mupdAt i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
  iunfold historyTInterp, historyInterp at Hσ
  icases Hσ with ⟨⟨%hh, Ha, Hs⟩, HT⟩
  imod H $$ %K %n %σ₁ %(histEvents h) %tp %hK %hi Hs with H
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hs, HX⟩
  imod mupd_elim (h := h) (n := n) (σ := σ₁) (tp := tp) $$ HX [Ha Hs HT] with H
  · iunfold historyTInterp, historyInterp
    iframe Ha Hs HT
    ipureintro
    exact hh
  imodintro
  imod H with H
  iapply mupdBase_intro
  iexact H

end mupdAt

/-! ### One step of the program -/

variable [Fairness.Assumptions Idx Expr State]

/-- One step of `lWP` for thread `i` running `fill K e₁`, in phases (`docs/program-logic.md`, §2),
the progress round at the move of the step under the declared assumptions, the history extended by
the entry of the step with its events `es`; `ν e₂ len efs` holds after a step to `e₂` that forks
the threads `efs` from the id `len`. -/
def lwp.step (s : Stuckness) (i : ThreadId) (E : CoPset) (e₁ : Expr)
    (ν : Expr → Nat → List Expr → PROP) : PROP :=
  iprop(∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
    (tp : ThreadPool Expr),
    ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
    historyTInterp h n σ₁ tp ={E,∅}=∗
    |=[n]=>m
    ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
    ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
      ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ -∗
      mprog n tp.length (Cfg.Crashed (tp, σ₁))
        (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂)) i
        (mphys n (n + 1) tp.length (tp.length + efs.length)
          (Cfg.Crashed (tp, σ₁)) (Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂))
          (|=[n + 1]=>m |={∅,E}=>
            historyTInterp (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
              (tp.set i (fill K e₂) ++ efs) ∗
            ν e₂ tp.length efs)))

theorem lwp.step_mono {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Expr}
    {ν₁ ν₂ : Expr → Nat → List Expr → PROP} :
    (∀ e₂ len efs, ν₁ e₂ len efs -∗ ν₂ e₂ len efs) ⊢
      lwp.step s i E e₁ ν₁ -∗ lwp.step s i E e₁ ν₂ := by
  unfold lwp.step
  iintro Hν H %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  ispecialize H $$ %es %e₂ %σ₂ %efs %hstep
  iapply mprog_wand $$ [Hν] H
  iintro H
  iapply mphys_wand $$ [Hν] H
  iintro H
  iapply mupdBase_wand $$ [Hν] H
  iintro H
  imod H with ⟨Hσ, H⟩
  imodintro
  iframe Hσ
  iapply Hν $$ H

/-- The postcondition of a forked thread `j` with postcondition `Φ`: it has terminated. -/
def lwp.liftTerm (j : ThreadId) (Φ : ThreadId → Val → PROP) : Val → PROP :=
  fun v => iprop(Th.done j ∗ Φ j v)

instance fromSep_liftTerm {j : ThreadId} {Φ : ThreadId → Val → PROP} {v : Val} :
    FromSep (lwp.liftTerm j Φ v) (Th.done j) (Φ j v) := ⟨.rfl⟩

instance intoSep_liftTerm {j : ThreadId} {Φ : ThreadId → Val → PROP} {v : Val} :
    IntoSep (lwp.liftTerm j Φ v) (Th.done j) (Φ j v) := ⟨.rfl⟩

omit [DecGS PROP K] [Fairness.Assumptions Idx Expr State] in
/-- A terminated thread meets the postcondition `True` of a forked thread. -/
theorem lwp.liftTerm_of_done (j : ThreadId) (v : Val) :
    Th.done j ⊢@{PROP} lwp.liftTerm j (fun _ _ => iprop(True)) v := by
  iintro Hd
  isplitl [Hd]
  · iexact Hd
  · itrivial

/-- One unfolding of `lWP`: the postcondition of a value, or one step after which the thread and
the forked threads continue. -/
def lwp.pre (s : Stuckness)
    (wp : ThreadId → CoPset → Expr → (Val → PROP) → PROP)
    (i : ThreadId) (E : CoPset) (e₁ : Expr) (Φ : Val → PROP) : PROP :=
  match toVal e₁ with
  | some v => iprop(|={E}=>m Φ v)
  | none =>
    lwp.step s i E e₁ fun e₂ len efs =>
      iprop(wp i E e₂ Φ ∗
        [∗list] j ↦ ef ∈ efs, wp (len + j) ⊤ ef (lwp.liftTerm (len + j) L.forkPost))

theorem lwp.pre_mono {s : Stuckness}
    {X Y : ThreadId → CoPset → Expr → (Val → PROP) → PROP} :
    □ (∀ i E e Φ, X i E e Φ -∗ Y i E e Φ) ⊢
      ∀ i E e Φ, lwp.pre s X i E e Φ -∗ lwp.pre s Y i E e Φ := by
  iintro #H %i %E %e %Φ Hpre
  unfold lwp.pre
  cases toVal e with
  | some v => iexact Hpre
  | none =>
    iapply lwp.step_mono $$ [] Hpre
    iintro %e₂ %len %efs ⟨Hlwp, Hefs⟩
    isplitl [Hlwp]
    · iapply H $$ Hlwp
    · iapply BigSepL.bigSepL_impl $$ Hefs
      iintro !> %j %ef %_ Hef
      iapply H $$ Hef

theorem lwp.pre_of_toVal_some {s : Stuckness}
    {X : ThreadId → CoPset → Expr → (Val → PROP) → PROP} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → PROP} {v : Val} (he : toVal e = some v) :
    lwp.pre s X i E e Φ = iprop(|={E}=>m Φ v) := by
  simp only [lwp.pre, he]

theorem lwp.pre_of_toVal_none {s : Stuckness}
    {X : ThreadId → CoPset → Expr → (Val → PROP) → PROP} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → PROP} (he : toVal e = none) :
    lwp.pre s X i E e Φ = lwp.step s i E e fun e₂ len efs =>
      iprop(X i E e₂ Φ ∗
        [∗list] j ↦ ef ∈ efs, X (len + j) ⊤ ef (lwp.liftTerm (len + j) L.forkPost)) := by
  simp only [lwp.pre, he]

/-- A model update at the mask of `lwp.pre` is absorbed. -/
theorem lwp.mupd_pre {s : Stuckness}
    {X : ThreadId → CoPset → Expr → (Val → PROP) → PROP} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → PROP} : (|={E}=>m lwp.pre s X i E e Φ) ⊢ lwp.pre s X i E e Φ := by
  unfold lwp.pre
  iintro H
  cases toVal e with
  | some v =>
    imod H
    iexact H
  | none =>
    unfold lwp.step mupd mupdFancy
    iintro %K %h %n %σ₁ %tp %hK %hi Hσ
    imod H $$ %h %n %σ₁ %tp Hσ with H
    imodintro
    imod H with H
    iapply fupd_mupdBase_elim
    imod H with ⟨Hσ, H⟩
    iapply H $$ %K %h %n %σ₁ %tp %hK %hi Hσ

theorem lwp.pre_stuck_mono {s₁ s₂ : Stuckness} (hs : s₁ ≤ s₂)
    {X : ThreadId → CoPset → Expr → (Val → PROP) → PROP} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → PROP} : lwp.pre s₁ X i E e Φ ⊢ lwp.pre s₂ X i E e Φ := by
  unfold lwp.pre
  cases toVal e with
  | some v => exact .rfl
  | none =>
    unfold lwp.step
    iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
    imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
    imodintro
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro
      exact Stuckness.maybeReducible_mono hs hred
    iexact H

/-- A step at the mask `E'` is a step at a larger mask `E`: the names of `E` outside `E'` are
closed around it. -/
theorem lwp.step_mask_mono {s : Stuckness} {i : ThreadId} {E' E : CoPset} {e : Expr}
    (hE : E' ⊆ E) {ν : Expr → Nat → List Expr → PROP} :
    lwp.step s i E' e ν ⊢ lwp.step s i E e ν := by
  unfold lwp.step
  iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
  imod fupd_mask_subseteq hE with Hclose
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  ispecialize H $$ %es %e₂ %σ₂ %efs %hstep
  iapply mprog_wand $$ [Hclose] H
  iintro H
  iapply mphys_wand $$ [Hclose] H
  iintro H
  iapply mupdBase_wand $$ [Hclose] H
  iintro H
  imod H with ⟨Hσ, H⟩
  imod Hclose
  imodintro
  iframe Hσ
  iexact H

/-- A step under an evaluation context `K`, at a larger mask, whose continuation is carried into the
context by a wand. -/
theorem lwp.step_bind (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)] {s : Stuckness}
    {i : ThreadId} {E' E : CoPset} {e : Expr} {ν ν' : Expr → Nat → List Expr → PROP}
    (he : toVal e = none) (hE : E' ⊆ E) :
    lwp.step s i E' e ν ∗ (∀ e₂ len efs, ν e₂ len efs -∗ ν' (fill K e₂) len efs) ⊢
      lwp.step s i E (fill K e) ν' := by
  unfold lwp.step
  iintro ⟨H, HK⟩ %K₁ %h %n %σ₁ %tp %hK₁ %hi Hσ
  rw [EvContext.fill_comp] at hi
  imod fupd_mask_subseteq hE with Hclose
  imod H $$ %(EvContextOps.comp K₁ K) %h %n %σ₁ %tp %(Language.Context.fillComp K₁ K) %hi Hσ
    with H
  isimp only [← EvContext.fill_comp] at H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    cases s
    · exact Language.Context.reducible_fill (fill K) hred
    · trivial
  iintro %es %e₂ %σ₂ %efs %hstep
  obtain ⟨e₂', rfl, hstep'⟩ := hK.primStep_fill_inv he hstep
  ispecialize H $$ %es %e₂' %σ₂ %efs %hstep'
  iapply mprog_wand $$ [HK Hclose] H
  iintro H
  iapply mphys_wand $$ [HK Hclose] H
  iintro H
  iapply mupdBase_wand $$ [HK Hclose] H
  iintro H
  imod H with ⟨Hσ, H⟩
  imod Hclose
  imodintro
  iframe Hσ
  iapply HK $$ H

/-- `lwp.pre` under an evaluation context `K`, at a larger mask, with a frame `F`, into a larger
family (`hmono`), when the continuation with the frame is carried into the context (`hX`). -/
theorem lwp.pre_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] {s : Stuckness}
    {X Y : ThreadId → CoPset → Expr → (Val → PROP) → PROP} {i : ThreadId} {E' E : CoPset}
    {e : Expr} {Ψ Φ : Val → PROP} {F : PROP} (he : toVal e = none) (hE : E' ⊆ E)
    (hX : ∀ e₂, X i E' e₂ Ψ ∗ F ⊢ Y i E (fill K e₂) Φ)
    (hmono : ∀ j E e Φ, X j E e Φ ⊢ Y j E e Φ) :
    lwp.pre s X i E' e Ψ ∗ F ⊢ lwp.pre s Y i E (fill K e) Φ := by
  rw [lwp.pre_of_toVal_none he,
    lwp.pre_of_toVal_none (Language.Context.toVal_eq_none_fill (K := fill K) he)]
  iintro ⟨H, HF⟩
  iapply lwp.step_bind K he hE
  isplitl [H]
  · iexact H
  iintro %e₂ %len %efs ⟨HX, Hefs⟩
  isplitl [HX HF]
  · iapply hX
    isplitl [HX]
    · iexact HX
    · iexact HF
  · iapply BigSepL.bigSepL_mono_of_forall (hmono _ _ _ _)
    iexact Hefs

/-- An update of the thread in front of a step is absorbed by the step. -/
theorem lwp.mupdAt_step {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
    {ν : Expr → Nat → List Expr → PROP} :
    lwp.mupdAt i E e (lwp.step s i E e ν) ⊣⊢
      lwp.step s i E e ν := by
  refine ⟨?_, lwp.mupdAt_intro⟩
  unfold lwp.mupdAt lwp.step mupdFancy
  iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hσ, H⟩
  iapply H $$ %K %h %n %σ₁ %tp %hK %hi Hσ

/-- An update of the thread in front of `lwp.pre` at a non-value is absorbed. -/
theorem lwp.mupdAt_pre {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
    {Z : ThreadId → CoPset → Expr → (Val → PROP) → PROP} {Φ : Val → PROP} (he : toVal e = none) :
    lwp.mupdAt i E e (lwp.pre s Z i E e Φ) ⊢
      lwp.pre s Z i E e Φ := by
  rw [lwp.pre_of_toVal_none he]
  exact lwp.mupdAt_step.1

end Lwp

end Lantana
