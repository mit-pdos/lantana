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

public import Lantana.ProgramLogic.GPaco
public import Lantana.ProgramLogic.Fairness
public import Lantana.ProgramLogic.OblForestRules
public import Lantana.ProgramLogic.Notation
public import Lantana.ProgramLogic.CallSpec

/-! # The liveness weakest precondition `lWP`

`lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}` is generalized parameterized coinduction (`gpaco`,
`NoStepIndex/ProgramLogic/Coinduction/GPaco.lean`) over `lwp.stepAt s J`, up to the closure
`lwp.clo` (bind, weakening, model updates, custody of the state interpretation), which is weakly
compatible with the step at every call specification `J` (`lwp.clo_wcompatible`). A step is the
postcondition of a value, or an update of the thread (`lwp.mupdAt`) before a step of the program
(`lwp.pre`, whose step is `lwp.step`) or a call of `J` (`lwp_call`); at `J = ∅` it is a step of
`lwp.pre` (`lwp.stepAt_empty`). `r` is usable at once (`lwp_base`), `g` after a step
(`lwp_step_intro`). Loops are proved by coinduction, `lwp_cofix` and `lwp_cofix_indexed`, whose
hypotheses on the new `g'` are entailments; `lwp_coind` and its variants are their forms in the
proof mode. The plain `lWP e @ s; i; E {{ Φ }}` is the greatest fixed point of `lwp.pre`
(`lwp_unfold`). Then the structural and derived rules and the proof-mode instances; see
`docs/program-logic.md`, §2.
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
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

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

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdAt_wand :
    (X -∗ Y) ⊢ lwp.mupdAt (Ectx := Ectx) i E e X -∗ lwp.mupdAt (Ectx := Ectx) i E e Y := by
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

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdAt_mono (h : X ⊢ Y) :
    lwp.mupdAt (Ectx := Ectx) i E e X ⊢ lwp.mupdAt (Ectx := Ectx) i E e Y :=
  (sep_emp.2.trans (sep_mono_right (wand_intro (emp_sep.1.trans h)))).trans
    (sep_comm.1.trans (wand_elim lwp.mupdAt_wand))

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdAt_frame_right :
    lwp.mupdAt (Ectx := Ectx) i E e X ∗ R ⊢ lwp.mupdAt (Ectx := Ectx) i E e iprop(X ∗ R) := by
  iintro ⟨H, HR⟩
  iapply lwp.mupdAt_wand $$ [HR] H
  iintro HX
  iframe

omit [Fairness.Assumptions Idx Expr State] in
/-- A model update is an update of any thread. -/
theorem lwp.mupd_mupdAt : (|={E}=>m X) ⊢ lwp.mupdAt (Ectx := Ectx) i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ %tp %_ %_ Hσ
  iapply mupd_elim $$ H Hσ

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdAt_intro : X ⊢ lwp.mupdAt (Ectx := Ectx) i E e X :=
  mupd_intro.trans lwp.mupd_mupdAt

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdAt_trans :
    lwp.mupdAt (Ectx := Ectx) i E e (lwp.mupdAt (Ectx := Ectx) i E e X) ⊢
      lwp.mupdAt (Ectx := Ectx) i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ %tp %hK %hi Hσ with H
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hσ, H⟩
  iapply H $$ %K %h %n %σ %tp %hK %hi Hσ

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdAt_idem :
    lwp.mupdAt (Ectx := Ectx) i E e (lwp.mupdAt (Ectx := Ectx) i E e X) ⊣⊢
      lwp.mupdAt (Ectx := Ectx) i E e X :=
  ⟨lwp.mupdAt_trans, lwp.mupdAt_intro⟩

omit [Fairness.Assumptions Idx Expr State] in
/-- A model update in front of an update of a thread is absorbed. -/
theorem lwp.mupd_mupdAt_elim :
    (|={E}=>m lwp.mupdAt (Ectx := Ectx) i E e X) ⊢ lwp.mupdAt (Ectx := Ectx) i E e X :=
  lwp.mupd_mupdAt.trans lwp.mupdAt_trans

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdAt_mask_mono (hE : E' ⊆ E) :
    lwp.mupdAt (Ectx := Ectx) i E' e X ⊢ lwp.mupdAt (Ectx := Ectx) i E e X := by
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

omit [Fairness.Assumptions Idx Expr State] in
/-- An update of a thread at `e` is one at `e` in an evaluation context. -/
theorem lwp.mupdAt_fill (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lwp.mupdAt (Ectx := Ectx) i E e X ⊢ lwp.mupdAt (Ectx := Ectx) i E (fill K e) X := by
  unfold lwp.mupdAt
  iintro H %K₁ %h %n %σ %tp %hK₁ %hi Hσ
  rw [EvContext.fill_comp] at hi
  iapply H $$ %(EvContextOps.comp K₁ K) %h %n %σ %tp %(Language.Context.fillComp K₁ K) %hi Hσ

/-- An update of the thread in front of a step is absorbed by the step. -/
theorem lwp.mupdAt_step {ν : Expr → Nat → List Expr → PROP} :
    lwp.mupdAt (Ectx := Ectx) i E e (lwp.step (Ectx := Ectx) s i E e ν) ⊣⊢
      lwp.step (Ectx := Ectx) s i E e ν := by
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
theorem lwp.mupdAt_pre {Z : ThreadId → CoPset → Expr → (Val → PROP) → PROP} {Φ : Val → PROP}
    (he : toVal e = none) :
    lwp.mupdAt (Ectx := Ectx) i E e (lwp.pre (Ectx := Ectx) s Z i E e Φ) ⊢
      lwp.pre (Ectx := Ectx) s Z i E e Φ := by
  rw [lwp.pre_of_toVal_none he]
  exact lwp.mupdAt_step.1

omit [Fairness.Assumptions Idx Expr State] in
/-- Custody of the state interpretation: an update of thread `i` at `e` from a base model update
at the current position that is handed the state interpretation, at the current state, events so
far and pool, in which `i` runs `e`, and returns it at the mask `E'`, then a model update from `E'`
back to `E`. -/
theorem lwp.mupdAt_of_stateInterp :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m X) ⊢ lwp.mupdAt (Ectx := Ectx) i E e X := by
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

namespace lwp.Internal

/-- `lwp.pre` on the uncurried arguments. -/
abbrev pre' (s : Stuckness) (X : Args (Expr := Expr) (Val := Val) (PROP := PROP) → PROP) :
    Args (Expr := Expr) (Val := Val) (PROP := PROP) → PROP
  | (i, E, e, Φ) => lwp.pre s (fun i E e Φ => X (i, E, e, Φ)) i E e Φ

theorem pre'_mono (s : Stuckness) :
    Lattice.Monotone (pre' (Expr := Expr) (Val := Val) (PROP := PROP) s) :=
  fun X Y h => Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
    iintro HX
    iapply lwp.pre_mono $$ [] HX
    iintro !> %i %E %e %Φ H
    iapply (Lattice.pi_le_iff_entails.1 h (i, E, e, Φ)) $$ H

theorem pre'_stuck_mono {s₁ s₂ : Stuckness} (hs : s₁ ≤ s₂)
    (X : Args (Expr := Expr) (Val := Val) (PROP := PROP) → PROP) : pre' s₁ X ≤ pre' s₂ X :=
  fun ⟨_, _, _, _⟩ => lwp.pre_stuck_mono hs

end lwp.Internal

namespace lwp

open Internal

/-! ### The closure -/

/-- Bind: `W (i, E', e, Ψ)` for `E' ⊆ E`, every value of `Ψ` continuing in the context `K` at `E`,
gives `(i, E, fill K e, Φ)`. -/
def bindClo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e', Φ) => iprop(∃ (K : Ectx) (E' : CoPset) (e : Expr) (Ψ : Val → PROP),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e' = fill K e ∧ E' ⊆ E⌝ ∗ W (i, E', e, Ψ) ∗
        ∀ v, Ψ v -∗ W (i, E, fill K ((v : Val) : Expr), Φ))

/-- Weakening: `W (i, E', e, Ψ)` for `E' ⊆ E`, every value of `Ψ` updating into `Φ` at `E`, gives
`(i, E, e, Φ)`. -/
def weakenClo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => iprop(∃ (E' : CoPset) (Ψ : Val → PROP), ⌜E' ⊆ E⌝ ∗ W (i, E', e, Ψ) ∗
      ∀ v, Ψ v ={E}=∗m Φ v)

/-- A model update at the mask of the judgment. -/
def mupdClo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => iprop(|={E}=>m W (i, E, e, Φ))

/-- Custody of the state interpretation (the premise of `lwp_stateInterp_mupd_gen`). -/
def stateInterpClo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => iprop(⌜toVal e = none⌝ ∗ ∃ E' : CoPset,
      ∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
        ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
        stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
          stateInterp σ es tp ∗ |={E',E}=>m W (i, E, e, Φ))

/-- The closure of `lWP`. -/
def clo (W : Hyp_gen Expr Val PROP) : Hyp_gen Expr Val PROP :=
  bindClo W ⊔ weakenClo W ⊔ mupdClo W ⊔ stateInterpClo W

section closure

variable {W : Hyp_gen Expr Val PROP} {i : ThreadId} {E E' : CoPset} {e : Expr} {Φ Ψ : Val → PROP}

omit [DecGS PROP K] [Crash Expr State Event Val] L in
theorem bindClo_monotone : Lattice.Monotone (bindClo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_right <| sep_mono (h _) <| forall_mono fun _ => wand_mono_right (h _)

omit [Fairness.Assumptions Idx Expr State] in
theorem weakenClo_monotone :
    Lattice.Monotone (weakenClo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => sep_mono_right <| sep_mono_left (h _)

omit [Fairness.Assumptions Idx Expr State] in
theorem mupdClo_monotone : Lattice.Monotone (mupdClo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ => mupd_mono (h _)

omit [Fairness.Assumptions Idx Expr State] in
theorem stateInterpClo_monotone :
    Lattice.Monotone (stateInterpClo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    sep_mono_right <| exists_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
      forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => imp_mono_right <|
        imp_mono_right <| wand_mono_right <| fupd_mono <| mupdBase_mono <| fupd_mono <|
          sep_mono_right <| mupd_mono (h _)

omit [Fairness.Assumptions Idx Expr State] in
theorem clo_monotone : Lattice.Monotone (clo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  fun _ _ h => Lattice.sup_le_sup (Lattice.sup_le_sup (Lattice.sup_le_sup (bindClo_monotone h)
    (weakenClo_monotone h)) (mupdClo_monotone h)) (stateInterpClo_monotone h)

omit [Fairness.Assumptions Idx Expr State] in
theorem bindClo_le_clo : bindClo W ≤ clo W :=
  Lattice.le_trans Lattice.le_sup_left (Lattice.le_trans Lattice.le_sup_left Lattice.le_sup_left)

omit [Fairness.Assumptions Idx Expr State] in
theorem weakenClo_le_clo : weakenClo W ≤ clo W :=
  Lattice.le_trans Lattice.le_sup_right (Lattice.le_trans Lattice.le_sup_left Lattice.le_sup_left)

omit [Fairness.Assumptions Idx Expr State] in
theorem mupdClo_le_clo : mupdClo W ≤ clo W :=
  Lattice.le_trans Lattice.le_sup_right Lattice.le_sup_left

omit [Fairness.Assumptions Idx Expr State] in
theorem stateInterpClo_le_clo : stateInterpClo W ≤ clo W := Lattice.le_sup_right

omit [DecGS PROP K] [Crash Expr State Event Val] L in
theorem bindClo_intro (K : Ectx) (hK : Language.Context (fill (Expr := Expr) K)) (hE : E' ⊆ E) :
    W (i, E', e, Ψ) ∗ (∀ v, Ψ v -∗ W (i, E, fill K ((v : Val) : Expr), Φ)) ⊢
      bindClo W (i, E, fill K e, Φ) := by
  dsimp only [bindClo]
  iintro ⟨H, HK⟩
  iexists K, E', e, Ψ
  isplitr
  · ipureintro
    exact ⟨hK, rfl, hE⟩
  isplitl [H]
  · iexact H
  · iexact HK

omit [Fairness.Assumptions Idx Expr State] in
theorem weakenClo_intro (hE : E' ⊆ E) :
    W (i, E', e, Ψ) ∗ (∀ v, Ψ v ={E}=∗m Φ v) ⊢ weakenClo W (i, E, e, Φ) := by
  dsimp only [weakenClo]
  iintro ⟨H, HK⟩
  iexists E', Ψ
  isplitr
  · ipureintro
    exact hE
  isplitl [H]
  · iexact H
  · iexact HK

omit [Fairness.Assumptions Idx Expr State] in
theorem stateInterpClo_intro (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m W (i, E, e, Φ)) ⊢
      stateInterpClo W (i, E, e, Φ) := by
  dsimp only [stateInterpClo]
  iintro H
  isplitr
  · ipureintro
    exact he
  iexists E'
  iexact H

end closure

/-! ### One step against a call specification -/

/-- One step of `lWP` against the call specification `J`: at a value, the postcondition after a
model update, as in `lwp.pre`; otherwise an update of the thread (`lwp.mupdAt`) before a step of
the program (`lwp.pre`) or a call of `J` (`lwp.CallSpec_gen.call`). -/
def stepAt (s : Stuckness) (J : CallSpec_gen Expr Val PROP) (W : Hyp_gen Expr Val PROP) :
    Hyp_gen Expr Val PROP
  | (i, E, e, Φ) => match toVal e with
    | some v => iprop(|={E}=>m Φ v)
    | none => lwp.mupdAt i E e
        iprop(lwp.pre s (fun i E e Φ => W (i, E, e, Φ)) i E e Φ ∨ J.call W (i, E, e, Φ))

section stepAt

variable {s : Stuckness} {J J' : CallSpec_gen Expr Val PROP} {W W' : Hyp_gen Expr Val PROP}
  {i : ThreadId} {E E' : CoPset} {e : Expr} {Φ Ψ : Val → PROP}

theorem stepAt_of_toVal_some {v : Val} (he : toVal e = some v) :
    stepAt s J W (i, E, e, Φ) = iprop(|={E}=>m Φ v) := by
  simp only [stepAt, he]

theorem stepAt_of_toVal_none (he : toVal e = none) :
    stepAt s J W (i, E, e, Φ) =
      lwp.mupdAt i E e iprop(pre' s W (i, E, e, Φ) ∨ J.call W (i, E, e, Φ)) := by
  simp only [stepAt, he]

theorem stepAt_monotone (s : Stuckness) (J : CallSpec_gen Expr Val PROP) :
    Lattice.Monotone (stepAt (Ectx := Ectx) s J) := fun X Y h =>
  Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
    cases he : toVal e with
    | some v => rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
    | none =>
      rw [stepAt_of_toVal_none he, stepAt_of_toVal_none he]
      exact lwp.mupdAt_mono (or_mono (pre'_mono s h (i, E, e, Φ))
        (CallSpec_gen.call_mono (Lattice.pi_le_iff_entails.1 h) _))

/-- A step of the program is one step. -/
theorem pre_stepAt (a : Args) : pre' s W a ⊢ stepAt (Ectx := Ectx) s J W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he]
    exact BIBase.Entails.of_eq (lwp.pre_of_toVal_some he)
  | none =>
    rw [stepAt_of_toVal_none he]
    exact or_intro_l.trans lwp.mupdAt_intro

/-- A call of `J` is one step. -/
theorem call_stepAt (a : Args) : J.call W a ⊢ stepAt (Ectx := Ectx) s J W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => exact (CallSpec_gen.call_not_value (by simp [he])).trans false_elim
  | none =>
    rw [stepAt_of_toVal_none he]
    exact or_intro_r.trans lwp.mupdAt_intro

/-- At the empty specification, one step is one of `lwp.pre`. -/
theorem stepAt_empty (a : Args) : stepAt (Ectx := Ectx) s ∅ W a ⊣⊢ pre' s W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine ⟨?_, pre_stepAt _⟩
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he]
    exact BIBase.Entails.of_eq (lwp.pre_of_toVal_some he).symm
  | none =>
    rw [stepAt_of_toVal_none he]
    exact (lwp.mupdAt_mono (or_elim .rfl ((CallSpec_gen.empty_call _).trans false_elim))).trans
      (lwp.mupdAt_pre he)

theorem stepAt_mono_iface (h : J ≤ J') (a : Args) :
    stepAt (Ectx := Ectx) s J W a ⊢ stepAt (Ectx := Ectx) s J' W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
  | none =>
    rw [stepAt_of_toVal_none he, stepAt_of_toVal_none he]
    exact lwp.mupdAt_mono (or_mono .rfl (CallSpec_gen.call_le h _))

theorem stepAt_stuck_mono {s₁ s₂ : Stuckness} (hs : s₁ ≤ s₂) (a : Args) :
    stepAt (Ectx := Ectx) s₁ J W a ⊢ stepAt (Ectx := Ectx) s₂ J W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
  | none =>
    rw [stepAt_of_toVal_none he, stepAt_of_toVal_none he]
    exact lwp.mupdAt_mono (or_mono (pre'_stuck_mono hs W _) .rfl)

/-- A model update in front of one step is absorbed. -/
theorem mupd_stepAt :
    (|={E}=>m stepAt (Ectx := Ectx) s J W (i, E, e, Φ)) ⊢
      stepAt (Ectx := Ectx) s J W (i, E, e, Φ) := by
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he]
    exact mupd_trans
  | none =>
    rw [stepAt_of_toVal_none he]
    exact lwp.mupd_mupdAt_elim

/-- An update of the thread in front of one step at a non-value is absorbed. -/
theorem mupdAt_stepAt (he : toVal e = none) :
    lwp.mupdAt (Ectx := Ectx) i E e (stepAt (Ectx := Ectx) s J W (i, E, e, Φ)) ⊢
      stepAt (Ectx := Ectx) s J W (i, E, e, Φ) := by
  rw [stepAt_of_toVal_none he]
  exact lwp.mupdAt_trans

/-- One step under an evaluation context `K` at a non-value, at a larger mask, with a frame `F`,
into a larger family (`hmono`), when each continuation with the frame is carried to the
continuation in the context (`hW`): `lwp.pre_bind` for a step of the program,
`CallSpec_gen.call_bind` for a call. -/
theorem stepAt_bind (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)] {F : PROP}
    (he : toVal e = none) (hE : E' ⊆ E)
    (hW : ∀ e₂, W (i, E', e₂, Ψ) ∗ F ⊢ W' (i, E, fill K e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    stepAt s J W (i, E', e, Ψ) ∗ F ⊢ stepAt s J W' (i, E, fill K e, Φ) := by
  rw [stepAt_of_toVal_none he, stepAt_of_toVal_none (hK.toVal_eq_none_fill he)]
  refine (sep_mono_left ((lwp.mupdAt_mask_mono hE).trans (lwp.mupdAt_fill K))).trans <|
    lwp.mupdAt_frame_right.trans (lwp.mupdAt_mono ?_)
  refine sep_or_right.1.trans (or_mono ?_ ?_)
  · exact lwp.pre_bind K he hE hW (fun j E e Φ => hmono (j, E, e, Φ))
  · exact J.call_bind K hE hW hmono

/-- Weakening of one step: at a larger mask and through a model-update wand from `Ψ` to `Φ`, into
a larger family (`hmono`), when each continuation with the wand is carried to the continuation at
`E` and `Φ` (`hW`). -/
theorem stepAt_weaken (hE : E' ⊆ E)
    (hW : ∀ e₂, W (i, E', e₂, Ψ) ∗ (∀ v, Ψ v ={E}=∗m Φ v) ⊢ W' (i, E, e₂, Φ))
    (hmono : ∀ a, W a ⊢ W' a) :
    stepAt s J W (i, E', e, Ψ) ∗ (∀ v, Ψ v ={E}=∗m Φ v) ⊢ stepAt s J W' (i, E, e, Φ) := by
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
    iintro ⟨H, HK⟩
    imod mupd_mask_mono hE $$ H with H
    iapply HK $$ H
  | none =>
    have h := stepAt_bind (s := s) (J := J) (W := W) (W' := W') (i := i) (e := e) (Ψ := Ψ)
      (Φ := Φ) (EvContextOps.empty : Ectx) he hE
      (fun e₂ => by rw [EvContext.fill_empty]; exact hW e₂) hmono
    rwa [EvContext.fill_empty] at h

end stepAt

/-! ### Weak compatibility: one step of each part -/

section compatible

variable {s : Stuckness} {J : CallSpec_gen Expr Val PROP} {W : Hyp_gen Expr Val PROP}
  {r g : Hyp_gen Expr Val PROP}

theorem le_gupaco_apply (a : Args) : W a ⊢ Lattice.gupaco (stepAt s J) clo W a :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base a

theorem stepAt_le_gupaco_apply (a : Args) :
    stepAt s J W a ⊢ Lattice.gupaco (stepAt s J) clo W a :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans (stepAt_monotone s J Lattice.gpaco_base)
    (Lattice.gpaco_step (stepAt_monotone s J))) a

theorem stepAt_le_stepAt_gupaco_apply (a : Args) :
    stepAt s J W a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a :=
  Lattice.pi_le_iff_entails.1 (stepAt_monotone s J Lattice.gpaco_base) a

/-- A part of the closure applied to the judgment is absorbed by it. -/
theorem clo_gpaco_apply {part : Hyp_gen Expr Val PROP → Hyp_gen Expr Val PROP}
    (hpart : ∀ X, part X ≤ clo X) (a : Args) :
    part (Lattice.gpaco (stepAt s J) clo r g) a ⊢ Lattice.gpaco (stepAt s J) clo r g a :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans (hpart _) (Lattice.clo_gpaco_le clo_monotone)) a

theorem clo_gupaco_apply {part : Hyp_gen Expr Val PROP → Hyp_gen Expr Val PROP}
    (hpart : ∀ X, part X ≤ clo X) (a : Args) :
    part (Lattice.gupaco (stepAt s J) clo W) a ⊢ Lattice.gupaco (stepAt s J) clo W a :=
  clo_gpaco_apply hpart a

theorem bindClo_stepAt (a : Args) :
    bindClo (stepAt s J W) a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a := by
  obtain ⟨i, E, e', Φ⟩ := a
  dsimp only [bindClo]
  iintro ⟨%K, %E', %e, %Ψ, %⟨hK, he, hE⟩, H, HK⟩
  subst he
  cases hv : toVal e with
  | some v =>
    obtain rfl := Iris.ProgramLogic.ToVal.coe_of_toVal_eq_some hv
    iapply mupd_stepAt
    icases (BIBase.BiEntails.of_eq (stepAt_of_toVal_some (s := s) (J := J) (W := W) (i := i)
      (E := E') (Φ := Ψ) hv)).1 $$ H with H
    imod mupd_mask_mono hE $$ H with H
    imodintro
    iapply stepAt_le_stepAt_gupaco_apply
    iapply HK $$ H
  | none =>
    haveI := hK
    have hB : ∀ e₁, iprop(W (i, E', e₁, Ψ) ∗
        ∀ v, Ψ v -∗ stepAt s J W (i, E, fill K ((v : Val) : Expr), Φ)) ⊢
        Lattice.gupaco (stepAt s J) clo W (i, E, fill K e₁, Φ) := fun e₁ => by
      iintro ⟨H, HK⟩
      iapply clo_gupaco_apply (fun _ => bindClo_le_clo)
      iapply bindClo_intro K hK hE
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iintro %v HΨ
        iapply stepAt_le_gupaco_apply
        iapply HK $$ HΨ
    iapply stepAt_bind K hv hE hB le_gupaco_apply
    isplitl [H]
    · iexact H
    · iexact HK

theorem weakenClo_stepAt (a : Args) :
    weakenClo (stepAt s J W) a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  dsimp only [weakenClo]
  refine exists_elim fun E' => exists_elim fun Ψ => pure_elim _ sep_elim_left fun hE =>
    sep_elim_right.trans (stepAt_weaken hE (fun _ => ?_) le_gupaco_apply)
  exact (sep_mono_left (le_gupaco_apply _)).trans <| (weakenClo_intro hE).trans <|
    clo_gupaco_apply (fun _ => weakenClo_le_clo) _

theorem mupdClo_stepAt (a : Args) :
    mupdClo (stepAt s J W) a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact mupd_stepAt.trans (stepAt_le_stepAt_gupaco_apply (i, E, e, Φ))

theorem stateInterpClo_stepAt (a : Args) :
    stateInterpClo (stepAt s J W) a ⊢ stepAt s J (Lattice.gupaco (stepAt s J) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine Entails.trans ?_ (stepAt_le_stepAt_gupaco_apply (i, E, e, Φ))
  dsimp only [stateInterpClo]
  iintro ⟨%he, %E', H⟩
  iapply mupdAt_stepAt he
  iapply lwp.mupdAt_of_stateInterp
  iexact H

/-- The closure is weakly compatible with one step against every call specification. -/
theorem clo_wcompatible (s : Stuckness) (J : CallSpec_gen Expr Val PROP) :
    Lattice.WCompatible (stepAt s J) (clo (Expr := Expr) (Val := Val) (PROP := PROP)) :=
  Lattice.wcompatible_sup (clo₁ := fun W => bindClo W ⊔ weakenClo W ⊔ mupdClo W)
    (clo₂ := stateInterpClo)
    (fun _ _ h => Lattice.sup_le_sup (Lattice.sup_le_sup (bindClo_monotone h)
      (weakenClo_monotone h)) (mupdClo_monotone h))
    stateInterpClo_monotone
    (fun _ => Lattice.sup_le (Lattice.sup_le (fun a => bindClo_stepAt a)
      (fun a => weakenClo_stepAt a)) (fun a => mupdClo_stepAt a))
    (fun _ a => stateInterpClo_stepAt a)

end compatible

/-- `lWP[J]` with the coinduction hypotheses `r`, usable at once, and `g`, usable after a step. -/
def gen (s : Stuckness) (J : CallSpec_gen Expr Val PROP) (r g : Hyp_gen Expr Val PROP)
    (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → PROP) : PROP :=
  Lattice.gpaco (stepAt s J) clo r g (i, E, e, Φ)

end lwp

instance instLwp : Lwp PROP Expr Val Stuckness ThreadId (lwp.Hyp_gen Expr Val PROP)
    (lwp.CallSpec_gen Expr Val PROP) where
  lwp J r g s := lwp.gen s J r g
  noHyp := ⊥
  noSpec := ∅

/-- `lWP[J]⟨r, g⟩` as a family on the arguments of `lWP`: the family that one step continues in
(`stepAt_lwp`, `lwp_call`). It is `Lattice.gpaco (lwp.stepAt s J) lwp.clo r g` (`judgment_eq`);
applied to arguments, it unfolds by reduction to the judgment, which the proof mode sees. -/
abbrev lwp.judgment (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP)
    (r g : lwp.Hyp_gen Expr Val PROP) : lwp.Hyp_gen Expr Val PROP :=
  fun a => lWP[J]⟨r, g⟩ a.2.2.1 @ s ; a.1 ; a.2.1 {{ a.2.2.2 }}

/-- Client code against `J`: the plain `lWP[J]` as a family on the arguments of `lWP`, that is
`lwp.judgment s J ⊥ ⊥` (`client_eq`). -/
abbrev lwp.client (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) :
    lwp.Hyp_gen Expr Val PROP :=
  fun a => lWP[J] a.2.2.1 @ s ; a.1 ; a.2.1 {{ a.2.2.2 }}

theorem lwp.judgment_eq (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP)
    (r g : lwp.Hyp_gen Expr Val PROP) :
    lwp.judgment s J r g = Lattice.gpaco (lwp.stepAt s J) lwp.clo r g :=
  rfl

theorem lwp.client_eq (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) :
    lwp.client s J = lwp.judgment s J ⊥ ⊥ :=
  rfl

/-! ## The defining equations and coinduction -/

section Coind
variable {s : Stuckness} {J J' : lwp.CallSpec_gen Expr Val PROP} {i : ThreadId} {E : CoPset}
  {e : Expr} {Φ : Val → PROP} {r g r' g' : lwp.Hyp_gen Expr Val PROP}

/-- `lWP[J]` with no hypothesis usable at once is one step into `lWP[J]` at the guarded hypothesis
(`Lattice.gpaco_bot_eq_step`, by the weak compatibility of the closure). -/
theorem lwp_unfold_at :
    lWP[J]⟨⊥, g⟩ e @ s; i; E {{ Φ }} ⊣⊢ lwp.stepAt s J (lwp.judgment s J g g) (i, E, e, Φ) :=
  BIBase.BiEntails.of_eq <| congrFun (Lattice.gpaco_bot_eq_step (lwp.stepAt_monotone s J)
    (lwp.clo_wcompatible s J)) (i, E, e, Φ)

/-- At the empty specification, `lWP` with no hypothesis usable at once is one step of `lwp.pre`
into `lWP` at the guarded hypothesis. -/
theorem lwp_bot_unfold :
    lWP⟨⊥, g⟩ e @ s; i; E {{ Φ }} ⊣⊢
      lwp.pre s (fun i E e Φ => lWP⟨g, g⟩ e @ s; i; E {{ Φ }}) i E e Φ :=
  lwp_unfold_at.trans (lwp.stepAt_empty (i, E, e, Φ))

/-- The plain `lWP` is the greatest fixed point of `lwp.pre`. -/
theorem lwp_unfold :
    lWP e @ s; i; E {{ Φ }} ⊣⊢ lwp.pre s (fun i E e Φ => lWP e @ s; i; E {{ Φ }}) i E e Φ :=
  lwp_bot_unfold

/-- The plain `lWP[J]` is the greatest fixed point of one step against `J`. -/
theorem lwp_eq_gfp : lwp.client s J = Lattice.gfp (lwp.stepAt s J) :=
  Lattice.gpaco_bot (lwp.stepAt_monotone s J) (lwp.clo_wcompatible s J)

/-- One step, after which the hypothesis `g` is usable. -/
theorem stepAt_lwp :
    lwp.stepAt s J (lwp.judgment s J g g) (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_step (lwp.stepAt_monotone s J)) (i, E, e, Φ)

/-- A step of `lwp.pre`, after which the hypothesis `g` is usable. -/
theorem lwp_step_intro :
    lwp.pre s (fun i E e Φ => lWP[J]⟨g, g⟩ e @ s; i; E {{ Φ }}) i E e Φ ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp.pre_stepAt (W := lwp.judgment s J g g) (i, E, e, Φ)).trans stepAt_lwp

/-- A call of `J`, after which the hypothesis `g` is usable. -/
theorem lwp_call :
    J.call (lwp.judgment s J g g) (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp.call_stepAt _).trans stepAt_lwp

theorem lwp_base : r (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base (i, E, e, Φ)

/-- The plain `lWP[J]` holds at any hypotheses. -/
theorem lwp_plain : lWP[J] e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone (lwp.stepAt_monotone s J)
    (Lattice.bot_le r) (Lattice.bot_le g)) (i, E, e, Φ)

theorem lwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r', g'⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone (lwp.stepAt_monotone s J) hr hg)
    (i, E, e, Φ)

/-- A judgment against `J` is one against any larger specification. -/
theorem lwp_mono_iface (h : J ≤ J') :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J']⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_mono (F := lwp.stepAt s J) (F' := lwp.stepAt s J')
    (clo := lwp.clo) (r := r) (g := g)
    fun _ => Lattice.pi_le_iff_entails.2 (lwp.stepAt_mono_iface h)) (i, E, e, Φ)

/-- A judgment at the empty specification is one against any specification. -/
theorem lwp_of_empty : lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  lwp_mono_iface (lwp.CallSpec_gen.empty_le J)

/-- A judgment whose hypotheses are the judgment at `J`, `r`, `g` is that judgment
(`Lattice.gpaco_gupaco`). -/
theorem lwp_hyp_self :
    lWP[J]⟨lwp.judgment s J r g, lwp.judgment s J r g⟩ e @ s; i; E {{ Φ }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_gupaco (lwp.stepAt_monotone s J) lwp.clo_monotone)
    (i, E, e, Φ)

/-- `lwp_hyp_self` with the guard kept (`Lattice.gpaco_gpaco`): the judgment at `J`, `r`, `g`
usable at once, and the one at `g ⊔ r` usable after a step. -/
theorem lwp_hyp_self_gen :
    lWP[J]⟨lwp.judgment s J r g, lwp.judgment s J (g ⊔ r) (g ⊔ r)⟩ e @ s; i; E {{ Φ }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_gpaco (lwp.stepAt_monotone s J) lwp.clo_monotone)
    (i, E, e, Φ)

/-- A judgment at the empty specification whose hypotheses are the judgment at `J`, `r`, `g` is that
judgment. -/
theorem lwp_hyp_self_of_empty :
    lWP⟨lwp.judgment s J r g, lwp.judgment s J r g⟩ e @ s; i; E {{ Φ }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  lwp_of_empty.trans lwp_hyp_self

/-- Coinduction (`Lattice.gpaco_cofix`): the family `l` satisfies `lWP[J]⟨r, g⟩` if it satisfies
`lWP[J]⟨r, g'⟩` at every `g'` above `g` and `l`. -/
theorem lwp_cofix {l : lwp.Hyp_gen Expr Val PROP}
    (h : ∀ g' : lwp.Hyp_gen Expr Val PROP, g ≤ g' → l ≤ g' →
      ∀ a, l a ⊢ lWP[J]⟨r, g'⟩ a.2.2.1 @ s; a.1; a.2.1 {{ a.2.2.2 }}) :
    l (i, E, e, Φ) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_cofix (lwp.stepAt_monotone s J) lwp.clo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2 (h g' hg hl)) (i, E, e, Φ)

/-- Coinduction for the configurations `(i x, E x, e x, Φ x)` under `I x`
(`Lattice.gpaco_cofix_indexed`). -/
theorem lwp_cofix_indexed {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset}
    {e : A → Expr} {Φ : A → Val → PROP}
    (h : ∀ g' : lwp.Hyp_gen Expr Val PROP, g ≤ g' → (∀ x, I x ⊢ g' (i x, E x, e x, Φ x)) →
      ∀ x, I x ⊢ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }})
    (x : A) : I x ⊢ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} :=
  Lattice.gpaco_cofix_indexed (lwp.stepAt_monotone s J) lwp.clo_monotone
    (a := fun x => (i x, E x, e x, Φ x)) h x

/-- Parameterized coinduction for the plain `lWP[J]`: a family that holds of the judgment with
itself as the guarded hypothesis is below the plain judgment. -/
theorem lwp_pcoind {X : lwp.Hyp_gen Expr Val PROP}
    (h : ∀ a, X a ⊢ lWP[J]⟨⊥, X⟩ a.2.2.1 @ s ; a.1 ; a.2.1 {{ a.2.2.2 }}) :
    X (i, E, e, Φ) ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp_cofix (l := X) fun _ _ hl a => (h a).trans (lwp_hyp_mono (fun _ => .rfl) hl)

/-- Coinduction in the proof mode over a family with its threads and masks, with `g ≤ g'` as a
fact (`lwp_cofix_indexed` at `□ P ∗ I x`). -/
theorem lwp_coind_gen_le {A : Type _} {I : A → PROP} {s : Stuckness} {i : A → ThreadId}
    {E : A → CoPset} {e : A → Expr} {Φ : A → Val → PROP} {r g : lwp.Hyp_gen Expr Val PROP} :
    □ (∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
        □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} := by
  suffices h : ∀ P : PROP, (P ⊢ ∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
      □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) →
      □ P ⊢ ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} from h _ .rfl
  intro P hP
  have key := lwp_cofix_indexed (s := s) (J := J) (r := r) (g := g)
    (I := fun x => iprop(□ P ∗ I x)) (i := i) (E := E) (e := e) (Φ := Φ) fun g' hg hl x => by
      iintro ⟨#HP, HI⟩
      iapply hP $$ HP %g' [] [] %x HI
      · ipureintro
        exact hg
      · iintro !> %z HI
        iapply hl z
        isplitl []
        · iexact HP
        · iexact HI
  iintro #HP %x HI
  iapply key x
  isplitl []
  · iexact HP
  · iexact HI

/-- Coinduction over a family with its threads and masks: the configurations of `I x` satisfy
`lWP[J]⟨r, g⟩` if they satisfy `lWP[J]⟨r, g'⟩` at every `g' ≥ g` that holds of them. -/
theorem lwp_coind_gen {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset}
    {e : A → Expr} {Φ : A → Val → PROP} :
    □ (∀ g' : lwp.Hyp_gen Expr Val PROP, □ (∀ a, g a -∗ g' a) -∗
        □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} := by
  iintro #H
  iapply lwp_coind_gen_le
  iintro !> %g' %hg #IH
  iapply H $$ %g' [] IH
  iintro !> %a Ha
  iapply (Lattice.pi_le_iff_entails.1 hg a) $$ Ha

/-- Coinduction: the configurations `(i, E, e x, Φ x)` for `I x` satisfy `lWP[J]⟨r, g⟩` if they
satisfy `lWP[J]⟨r, g'⟩` at every `g' ≥ g` that holds of them. -/
theorem lwp_coind {A : Type _} {I : A → PROP} {e : A → Expr} {Φ : A → Val → PROP} :
    □ (∀ g' : lwp.Hyp_gen Expr Val PROP, □ (∀ a, g a -∗ g' a) -∗
        □ (∀ x, I x -∗ g' (i, E, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; i; E {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; i; E {{ Φ x }} := by
  have h := lwp_coind_gen (s := s) (J := J) (r := r) (g := g) (I := I) (i := fun _ => i)
    (E := fun _ => E) (e := e) (Φ := Φ)
  exact h

/-- Coinduction with `g ≤ g'` as a fact, so that the judgments of the context at `g` can be
restated at `g'` by `lwp_hyp_mono`. -/
theorem lwp_coind_le {A : Type _} {I : A → PROP} {e : A → Expr} {Φ : A → Val → PROP} :
    □ (∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
        □ (∀ x, I x -∗ g' (i, E, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; i; E {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; i; E {{ Φ x }} := by
  have h := lwp_coind_gen_le (s := s) (J := J) (r := r) (g := g) (I := I) (i := fun _ => i)
    (E := fun _ => E) (e := e) (Φ := Φ)
  exact h

/-- Coinduction for the plain `lWP[J]`: a family that steps into itself or into `lWP[J]` is below
`lWP[J]`. -/
theorem lwp_coind_plain (Ψ : ThreadId → CoPset → Expr → (Val → PROP) → PROP)
    (h : ∀ i E e Φ, Ψ i E e Φ ⊢
      lwp.pre s (fun i E e Φ => iprop(Ψ i E e Φ ∨ lWP[J] e @ s ; i ; E {{ Φ }})) i E e Φ) :
    Ψ i E e Φ ⊢ lWP[J] e @ s; i; E {{ Φ }} := by
  refine lwp_cofix (r := ⊥) (g := ⊥) (l := fun a => Ψ a.1 a.2.1 a.2.2.1 a.2.2.2) ?_
  rintro g' - hl ⟨i, E, e, Φ⟩
  refine (h i E e Φ).trans (Entails.trans ?_ lwp_step_intro)
  iintro H
  iapply lwp.pre_mono $$ [] H
  iintro !> %i %E %e %Φ H
  icases H with (H | H)
  · iapply lwp_base
    iapply (Lattice.pi_le_iff_entails.1 hl (i, E, e, Φ)) $$ H
  · iapply lwp_plain
    iexact H

end Coind

/-! ## Structural rules -/

section Rules
variable {s s₁ s₂ : Stuckness} {J : lwp.CallSpec_gen Expr Val PROP} {i : ThreadId}
  {E E₁ E₂ : CoPset} {e : Expr} {Φ Ψ : Val → PROP} {P : PROP} {r g : lwp.Hyp_gen Expr Val PROP}

theorem fupd_lwp : (|={E}=> lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (fupd_mupd E E _).trans (lwp.clo_gpaco_apply (fun _ => lwp.mupdClo_le_clo) (i, E, e, Φ))

theorem mupd_lwp : (|={E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  lwp.clo_gpaco_apply (fun _ => lwp.mupdClo_le_clo) (i, E, e, Φ)

/-- Custody of the state interpretation, with a second mask: before a step of thread `i`, a base
model update at the current position is handed the state interpretation, at the current state,
events so far and pool, in which `i` runs `e`, and returns it at the mask `E'` with the weakest
precondition under a model update from `E'` back to `E`. -/
theorem lwp_stateInterp_mupd_gen {E' : CoPset} (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp.stateInterpClo_intro (W := lwp.judgment s J r g) he).trans
    (lwp.clo_gpaco_apply (fun _ => lwp.stateInterpClo_le_clo) (i, E, e, Φ))

/-- Custody of the state interpretation: before a step of thread `i`, a base model update at the
current position is handed the state interpretation, at the current state, events so far and
pool, in which `i` runs `e`, and returns it with the weakest precondition. -/
theorem lwp_stateInterp_mupd (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E}=>
        stateInterp σ es tp ∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_stateInterp_mupd_gen (E' := E) he
  iintro %K %n %σ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ %es %tp %hK %hi Hs with H
  imodintro
  iapply mupdBase_wand $$ [] H
  iintro H
  imod H with ⟨Hs, Hwp⟩
  imodintro
  iframe Hs
  iapply mupd_intro $$ Hwp

theorem lwp_value_mupd_of_toVal {v : Val} (he : toVal e = some v) :
    lWP[J] e @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v :=
  lwp_unfold_at.trans (BIBase.BiEntails.of_eq (lwp.stepAt_of_toVal_some he))

theorem lwp_value_mupd' {v : Val} : lWP[J] (v : Expr) @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v :=
  lwp_value_mupd_of_toVal (Iris.ProgramLogic.ToVal.toVal_coe v)

theorem lwp_strong_mono_mupd (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lWP[J]⟨r, g⟩ e @ s₁; i; E₁ {{ Φ }} ⊢
      (∀ v, Φ v ={E₂}=∗m Ψ v) -∗ lWP[J]⟨r, g⟩ e @ s₂; i; E₂ {{ Ψ }} :=
  wand_intro <| (sep_mono_left (Lattice.pi_le_iff_entails.1
    (Lattice.gpaco_mono (F := lwp.stepAt s₁ J) (F' := lwp.stepAt s₂ J) (clo := lwp.clo)
      (r := r) (g := g) fun _ => Lattice.pi_le_iff_entails.2 (lwp.stepAt_stuck_mono hs))
      (i, E₁, e, Φ))).trans <|
    (lwp.weakenClo_intro hE).trans
      (lwp.clo_gpaco_apply (fun _ => lwp.weakenClo_le_clo) (i, E₂, e, Ψ))

theorem lwp_strong_mono (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lWP[J]⟨r, g⟩ e @ s₁; i; E₁ {{ Φ }} ⊢
      (∀ v, Φ v ={E₂}=∗ Ψ v) -∗ lWP[J]⟨r, g⟩ e @ s₂; i; E₂ {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_strong_mono_mupd hs hE $$ H
  iintro %v Hv
  iapply fupd_mupd
  iapply HΦ $$ Hv

theorem lwp_mupd :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m Φ v }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_value_mupd {v : Val} [h : Language.IntoVal e v] :
    lWP[J] e @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v := by
  obtain ⟨rfl⟩ := h
  exact lwp_value_mupd'

/-- The introduction direction of `lwp_value_mupd_of_toVal`, at any hypotheses. -/
theorem lwp_value_mupd_intro_of_toVal {v : Val} (he : toVal e = some v) :
    (|={E}=>m Φ v) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (BIBase.Entails.of_eq (lwp.pre_of_toVal_some he).symm).trans lwp_step_intro

/-- The introduction direction of `lwp_value_mupd'`, at any hypotheses. -/
theorem lwp_value_mupd_intro' {v : Val} :
    (|={E}=>m Φ v) ⊢ lWP[J]⟨r, g⟩ (v : Expr) @ s; i; E {{ Φ }} :=
  lwp_value_mupd_intro_of_toVal (Iris.ProgramLogic.ToVal.toVal_coe v)

/-- The introduction direction of `lwp_value_mupd`, at any hypotheses. -/
theorem lwp_value_mupd_intro {v : Val} [h : Language.IntoVal e v] :
    (|={E}=>m Φ v) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  obtain ⟨rfl⟩ := h
  exact lwp_value_mupd_intro'

theorem lwp_value' {v : Val} : Φ v ⊢ lWP[J]⟨r, g⟩ (v : Expr) @ s; i; E {{ Φ }} :=
  mupd_intro.trans lwp_value_mupd_intro'

theorem lwp_value {v : Val} [Language.IntoVal e v] : Φ v ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  mupd_intro.trans lwp_value_mupd_intro

/-- The value case of `lwp_atomic_mupd`. -/
private theorem lwp_atomic_value {e₂ : Expr} {v₂ : Val} (he₂ : toVal e₂ = some v₂)
    {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
    {X : PROP} :
    lWP e₂ @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }} ⊢ historyTInterp h n σ tp -∗ X -∗
      |={E₂,∅}=> |=[n]=>m |={∅,E₁}=>
        (historyTInterp h n σ tp ∗ (lWP e₂ @ s; i; E₁ {{ Φ }} ∗ X)) := by
  iintro H Hσ HX
  ihave H := (lwp_value_mupd_of_toVal he₂).mp $$ H
  ihave H := mupd_trans $$ H
  imod mupd_elim $$ H Hσ with H
  imodintro
  imod H with H
  imodintro
  imod H with ⟨Hσ, HΦ⟩
  imodintro
  iframe Hσ HX
  iapply (lwp_value_mupd_of_toVal he₂).mpr
  iapply mupd_intro $$ HΦ

/-- For an atomic expression, the masks may change around it; the premise is plain. -/
theorem lwp_atomic_mupd [hatom : Language.Atomic ↑s e] :
    (|={E₁,E₂}=>m lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }}) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  have hplain : lWP e @ s; i; E₁ {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} :=
    lwp_plain.trans lwp_of_empty
  refine Entails.trans ?_ hplain
  simp only [(lwp_unfold (e := e)).to_eq, lwp.pre]
  iintro H
  cases toVal e with
  | some v =>
    imod H
    imod H
    iexact H
  | none =>
    unfold lwp.step
    iintro %K %h %n %σ₁ %tp %hK %hi Hσ
    imod mupd_elim $$ H Hσ with H
    imodintro
    imod H with H
    iapply fupd_mupdBase_elim
    imod H with ⟨Hσ, H⟩
    imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
    imodintro
    imod H with ⟨%hred, H⟩
    imodintro
    isplitr
    · ipureintro
      exact hred
    iintro %es %e₂ %σ₂ %efs %hstep
    ispecialize H $$ %es %e₂ %σ₂ %efs %hstep
    iapply mprog_wand $$ [] H
    iintro H
    iapply mphys_wand $$ [] H
    iintro H
    imod H with H
    iapply fupd_mupdBase_elim
    imod H with ⟨Hσ, H, Hefs⟩
    have hat := hatom.atomic hstep
    cases s with
    | NotStuck =>
      cases he₂ : toVal e₂ with
      | some v₂ => iapply lwp_atomic_value he₂ $$ H Hσ Hefs
      | none =>
        isimp only [(lwp_unfold (e := e₂)).to_eq, lwp.pre, he₂, lwp.step] at H
        imod H $$ %K %_ %_ %_ %_ %hK %(List.getElem?_set_append hi) Hσ with H
        imodintro
        imod H with ⟨%hred₂, -⟩
        exact (Language.not_reducible_iff_irreducible.mpr hat hred₂).elim
    | MaybeStuck =>
      obtain ⟨v₂, he₂⟩ := Option.isSome_iff_exists.mp hat
      iapply lwp_atomic_value he₂ $$ H Hσ Hefs

/-- Bind with the continuation as a wand, from a smaller mask. -/
theorem lwp_bind_wand (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)] {E' : CoPset}
    (hE : E' ⊆ E) :
    lWP[J]⟨r, g⟩ e @ s; i; E' {{ Ψ }} ∗
        (∀ v, Ψ v -∗ lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} :=
  (lwp.bindClo_intro K hK hE).trans
    (lwp.clo_gpaco_apply (fun _ => lwp.bindClo_le_clo) (i, E, fill K e, Φ))

theorem lwp_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v, lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans <|
    lwp_bind_wand K Std.LawfulSet.subset_refl

/-- Bind with a guarded continuation: an expression that is not a value takes a step first
(`lwp_unfold_at`), so its continuation may use the guarded hypothesis `g` at once. -/
theorem lwp_bind_guarded (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)]
    (he : toVal e = none) :
    lWP[J]⟨⊥, g⟩ e @ s; i; E {{ Ψ }} ∗
        (∀ v, Ψ v -∗ lWP[J]⟨g, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} :=
  (sep_mono_left lwp_unfold_at.1).trans <|
    (lwp.stepAt_bind K he Std.LawfulSet.subset_refl (fun _ => lwp_bind_wand K
      Std.LawfulSet.subset_refl) fun _ => .rfl).trans stepAt_lwp

theorem lwp_bind_step (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v,
      |={E}=>m lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_bind K
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply mupd_lwp $$ Hv

theorem lwp_bind_mupd (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    (|={E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ v,
      |={E}=>m lWP[J]⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }}) ⊢
      |={E}=>m lWP[J]⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply lwp_bind_step K $$ H

theorem mupd_lwp_mupd :
    (|={E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m Φ v }}) ⊢
      |={E}=>m lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply lwp_mupd $$ H

/-! ## Derived rules -/

theorem lwp_fupd :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=> Φ v }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

/-- For an atomic expression, the masks may change around it; the premise is plain. -/
theorem lwp_atomic [Language.Atomic ↑s e] :
    (|={E₁,E₂}=> lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=> Φ v }}) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  iintro H
  iapply lwp_atomic_mupd
  iapply fupd_mupd
  imod H
  imodintro
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply fupd_mupd $$ Hv

theorem lwp_step_mupd (_ : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=>m |={E₂,E₁}=>m P) ∗ lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ v, P -∗ |={E₁}=>m Φ v }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  iintro ⟨HP, H⟩
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwp_step_fupd (_ : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> P) ∗ lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ v, P ={E₁}=∗ Φ v }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  iintro ⟨HP, H⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwp_mono (h : ∀ v, Φ v ⊢ Ψ v) :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply h $$ Hv

theorem lwp_stuck_mono (hs : s₁ ≤ s₂) :
    lWP[J]⟨r, g⟩ e @ s₁; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s₂; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono hs Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_stuck_weaken : lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ i; E ?{{ Φ }} :=
  lwp_stuck_mono (by cases s <;> simp [LE.le])

theorem lwp_mask_mono (hE : E₁ ⊆ E₂) :
    lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_frame_left {R : PROP} :
    R ∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwp_frame_right {R : PROP} :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ∗ R ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwp_frame_step_left {R : PROP} (he : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> R) ∗ lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ Φ }} ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_step_fupd he hE
  isplitl [HR]
  · iexact HR
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iintro HR
  imodintro
  iframe

theorem lwp_frame_step_right {R : PROP} (he : toVal e = none) (hE : E₂ ⊆ E₁) :
    lWP[J]⟨r, g⟩ e @ s; i; E₂ {{ Φ }} ∗ (|={E₁,E₂}=> |={E₂,E₁}=> R) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_mono (fun _ => sep_comm.mp)
  iapply lwp_frame_step_left he hE
  iframe

theorem lwp_frame_step_left' {R : PROP} (he : toVal e = none) :
    R ∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_frame_step_left he Std.LawfulSet.subset_refl
  iframe

theorem lwp_frame_step_right' {R : PROP} (he : toVal e = none) :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ∗ R ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_frame_step_right he Std.LawfulSet.subset_refl
  iframe

theorem lwp_wand :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ (∀ v, Φ v -∗ Ψ v) -∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply HΦ $$ Hv

theorem lwp_wand_left :
    (∀ v, Φ v -∗ Ψ v) ∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro ⟨HΦ, H⟩
  iapply lwp_wand $$ H HΦ

theorem lwp_wand_right :
    lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} ∗ (∀ v, Φ v -∗ Ψ v) ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro ⟨H, HΦ⟩
  iapply lwp_wand $$ H HΦ

theorem lwp_frame_wand {R : PROP} :
    R ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ v, R -∗ Φ v }} -∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro HR H
  iapply lwp_wand $$ H
  iintro %v HΦ
  iapply HΦ $$ HR

end Rules

/-! ## Proof-mode instances -/

section ProofMode

variable {s : Stuckness} {J : lwp.CallSpec_gen Expr Val PROP} {i : ThreadId} {E E₁ E₂ : CoPset}
  {e : Expr} {Φ Ψ : Val → PROP} {P R : PROP} {r g : lwp.Hyp_gen Expr Val PROP}

instance frameLwp {p : Bool} [H : ∀ v, FrameInstantiateExistDisabled p R (Φ v) (Ψ v)] :
    Frame p R (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) (lWP[J]⟨r, g⟩ e @ s; i; E {{ Ψ }}) where
  frame := lwp_frame_left.trans (lwp_mono fun v => (H v).frame_instantiatiate_exist_disabled.frame)

instance (priority := default + 10) elimModalFupdLwp {p io} :
    ElimModal True p io false iprop(|={E}=> P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans (fupd_wand_right.trans fupd_lwp)

instance elimModalBupdLwp {p io} :
    ElimModal True p io false iprop(|==> P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_mono (fupd_of_bupd (E := E)))).trans
    ((elimModalFupdLwp (p := p) (io := io)).elim_modal trivial)

instance (priority := default + 10) elimModalMupdLwp {p io} :
    ElimModal True p io false (|={E}=>m P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_lwp

/-- The error message for a non-mask-changing update at a mask other than the goal's. -/
instance (priority := low) elimModalFupdLwp_wrongMask {p io} :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
Use `iapply fupd_lwp; imod (fupd_mask_subseteq E₂)` to adjust the mask of your goal to `E₂`")
      p io false iprop(|={E₂}=> P) iprop(False) (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      iprop(False) where
  elim_modal := nofun

/-- A mask-changing update before an atomic expression: the goal becomes a plain `lWP` at the
update's final mask. -/
instance elimModalFupdLwpAtomic {p io} :
    ElimModal (Language.Atomic ↑s e) p io false iprop(|={E₁,E₂}=> P) P
      (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }}) (lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=> Φ v }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans
    (fupd_wand_right.trans lwp_atomic)

/-- A mask-changing model update before an atomic expression: the goal becomes a plain `lWP` at
the update's final mask. -/
instance elimModalMupdLwpAtomic {p io} :
    ElimModal (Language.Atomic ↑s e) p io false (|={E₁,E₂}=>m P) P
      (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }}) (lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans lwp_atomic_mupd

/-- Error message for a mask-changing update in front of a non-atomic expression. -/
instance (priority := low) elimModalFupdLwpAtomic_wrongMask {E₂' : CoPset} {p io} :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
Use `imod (fupd_mask_subseteq E₂)` to adjust the mask of your goal to `E₂`")
      p io false iprop(|={E₂,E₂'}=> P) iprop(False) (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      iprop(False) where
  elim_modal := nofun

instance addModalFupdLwp : AddModal iprop(|={E}=> P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  add_modal := fupd_wand_right.trans fupd_lwp

instance addModalMupdLwp : AddModal (|={E}=>m P) P (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  add_modal := mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_lwp

/-- Opening an accessor around an atomic expression: the goal at the inner mask is plain. -/
instance (priority := low) elimAcc_lwp_atomic {X : Type} (α β : X → PROP)
    (γ : X → Option (PROP)) :
    ElimAcc (Language.Atomic ↑s e) (fupd E₁ E₂) (fupd E₂ E₁) α β γ
      (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      (fun x => lWP e @ s; i; E₂ {{ v, |={E₂}=> β x ∗ (γ x -∗? Φ v) }}) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %atomic Hinner >⟨%x, Hα, Hclose⟩
    iapply lwp_wand $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %v >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases (γ x) with
      | none => iexact HΦ
      | some P => iapply HΦ $$ Hclose

/-- Opening a model-update accessor around an atomic expression: the goal at the inner mask is
plain. -/
instance (priority := low) elimAcc_lwp_atomic_mupd {X : Type} (α β : X → PROP)
    (γ : X → Option (PROP)) :
    ElimAcc (Language.Atomic ↑s e) (mupd (Expr := Expr) (State := State) E₁ E₂)
      (mupd (Expr := Expr) (State := State) E₂ E₁) α β γ
      (lWP[J]⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      (fun x => lWP e @ s; i; E₂ {{ v, |={E₂}=>m β x ∗ (γ x -∗? Φ v) }}) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %atomic Hinner >⟨%x, Hα, Hclose⟩
    iapply lwp_wand $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %v >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases (γ x) with
      | none => iexact HΦ
      | some P => iapply HΦ $$ Hclose

instance elimAcc_lwp_nonatomic {X : Type} (α β : X → PROP) (γ : X → Option (PROP)) :
    ElimAcc True (fupd E E) (fupd E E) α β γ (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (fun x => lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=> β x ∗ (γ x -∗? Φ v) }}) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    iapply lwp_fupd
    iapply lwp_wand $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %v >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases (γ x) with
      | none => iexact HΦ
      | some P => iapply HΦ $$ Hclose

instance elimAcc_lwp_nonatomic_mupd {X : Type} (α β : X → PROP)
    (γ : X → Option (PROP)) :
    ElimAcc True (mupd (Expr := Expr) (State := State) E E)
      (mupd (Expr := Expr) (State := State) E E) α β γ (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }})
      (fun x => lWP[J]⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m β x ∗ (γ x -∗? Φ v) }}) where
  elim_acc := by
    dsimp only [accessor, BIBase.wandM, Option.getD]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    iapply lwp_mupd
    iapply lwp_wand $$ [Hinner Hα]
    · iapply Hinner $$ Hα
    · iintro %v >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      cases (γ x) with
      | none => iexact HΦ
      | some P => iapply HΦ $$ Hclose

/-- `iexact`/`iapply` of a plain `lWP` hypothesis, at the empty specification, in a goal against
any specification with hypotheses. -/
instance fromAssumptionLwpPlain (p : Bool) :
    FromAssumption p .in (lWP e @ s; i; E {{ Φ }}) (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  from_assumption := intuitionisticallyIf_elim.trans (lwp_plain.trans lwp_of_empty)

/-- `iexact`/`iapply` of a plain `lWP[J]` hypothesis in a goal against `J` with hypotheses. -/
instance fromAssumptionLwpSpec (p : Bool) :
    FromAssumption p .in (lWP[J] e @ s; i; E {{ Φ }}) (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  from_assumption := intuitionisticallyIf_elim.trans lwp_plain

set_option synthInstance.checkSynthOrder false in
/-- `iapply` of a plain specification (a wand into `lWP`, at the empty specification) in a goal
against any specification with hypotheses. -/
instance (priority := low) intoWandLwpPlain (p q : Bool) (P P' : PROP)
    [h : FromAssumption q .out P P'] :
    IntoWand p q iprop(P' -∗ lWP e @ s; i; E {{ Φ }}) (.matching .result) P
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  into_wand := (intuitionisticallyIf_mono <| wand_mono h.1 (lwp_plain.trans lwp_of_empty)).trans
    intuitionisticallyIf_elim

set_option synthInstance.checkSynthOrder false in
/-- `iapply` of a specification against `J` (a wand into `lWP[J]`) in a goal against `J` with
hypotheses. -/
instance (priority := low) intoWandLwpSpec (p q : Bool) (P P' : PROP)
    [h : FromAssumption q .out P P'] :
    IntoWand p q iprop(P' -∗ lWP[J] e @ s; i; E {{ Φ }}) (.matching .result) P
      (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  into_wand := (intuitionisticallyIf_mono <| wand_mono h.1 lwp_plain).trans
    intuitionisticallyIf_elim

end ProofMode

end Lwp

end Lantana
