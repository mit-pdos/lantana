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

public import Lantana.ProgramLogic.ModelUpdate.Laws
public import Lantana.ProgramLogic.WeakestPre.Program

/-! # The step functional

The step functional `lwpPre β d` of the weakest precondition under the bound `β` at the decoder
`d`, and its parts. An update of a thread (`lwp.mupdAt`) is a model update that may read the pool
in which the thread runs: it is handed the history and the temporal interpretation of a pool in
which thread `i` runs `e` in an evaluation context, and gives them back. One step of a thread
(`lwp.step`), in phases: the masked update to the empty mask, the model update at the position of
the history, the reducibility of the thread and, for every step of it, the progress round of the
thread at the move of the declared fairness assumptions, the physical round and the masked update
back, which extends the history by the entry of the step. `lwpPre β d W` is, at a value, the
model update into the postcondition and, otherwise, one step after which the thread continues in
`W` at the same mask, and each forked thread in `W` at the full mask `⊤` with the postcondition of
forked threads and its termination (`lwp.liftTerm`). The rules proved here for any fixed point or
pre-fixed point of `lwpPre β d` hold of the weakest precondition. See
`docs/program-logic.md`, §2.

## Main statements
`lwp.mupdAt`, `lwp.mupdAt_of_stateInterp`, `lwp.step`, `lwp.step_bind`, `lwp.liftTerm`,
`lwpPre`, `lwpPre_monotone`, `lwpPre_bind` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext EvContextOps)
open Iris.ProgramLogic.PrimStep (primStep Reducible Irreducible)
open Iris.ProgramLogic.Language (Atomic not_reducible_iff_irreducible)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal toVal_coe)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [L : LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ## The update of a thread -/

/-- A model update that thread `i` may do while it runs `e`, at the mask `E`, under the bound `β`
at the decoder `d`: it is handed the history and the temporal interpretation of a pool in which
`i` runs `e` in an evaluation context, and gives them back. A model update is one that does not
read the pool (`lwp.mupd_mupdAt`); custody of the state interpretation is one that does
(`lwp.mupdAt_of_stateInterp`). -/
def lwp.mupdAt (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (i : ThreadId) (E : NSet Name) (e : Expr) (X : iProp B GF) : iProp B GF :=
  iprop(∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr), ⌜Language.Context (fill (Expr := Expr) K)⌝ →
    ⌜tp[i]? = some (fill K e)⌝ →
    historyTInterp β d h n σ tp -∗ mupdFancy β d E E n iprop(historyTInterp β d h n σ tp ∗ X))

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

section mupdAt

variable {i : ThreadId} {E E' : NSet Name} {e : Expr} {X Y R : iProp B GF}

theorem lwp.mupdAt_wand :
    (X -∗ Y) ⊢ lwp.mupdAt β d i E e X -∗ lwp.mupdAt β d i E e Y := by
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

theorem lwp.mupdAt_mono (h : X ⊢ Y) : lwp.mupdAt β d i E e X ⊢ lwp.mupdAt β d i E e Y :=
  (sep_emp.2.trans (sep_mono_right (wand_intro (emp_sep.1.trans h)))).trans
    (sep_comm.1.trans (wand_elim lwp.mupdAt_wand))

theorem lwp.mupdAt_frame_right :
    lwp.mupdAt β d i E e X ∗ R ⊢ lwp.mupdAt β d i E e iprop(X ∗ R) := by
  iintro ⟨H, HR⟩
  iapply lwp.mupdAt_wand $$ [HR] H
  iintro HX
  iframe

theorem lwp.mupd_mupdAt : mupd β d E E X ⊢ lwp.mupdAt β d i E e X := by
  unfold lwp.mupdAt
  iintro H %K %h %n %σ %tp %_ %_ Hσ
  iapply mupd_elim $$ H Hσ

theorem lwp.mupdAt_intro : X ⊢ lwp.mupdAt β d i E e X :=
  mupd_intro.trans lwp.mupd_mupdAt

theorem lwp.mupdAt_trans :
    lwp.mupdAt β d i E e (lwp.mupdAt β d i E e X) ⊢ lwp.mupdAt β d i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ %tp %hK %hi Hσ with H
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hσ, H⟩
  iapply H $$ %K %h %n %σ %tp %hK %hi Hσ

theorem lwp.mupdAt_idem :
    lwp.mupdAt β d i E e (lwp.mupdAt β d i E e X) ⊣⊢ lwp.mupdAt β d i E e X :=
  ⟨lwp.mupdAt_trans, lwp.mupdAt_intro⟩

theorem lwp.mupd_mupdAt_elim :
    mupd β d E E (lwp.mupdAt β d i E e X) ⊢ lwp.mupdAt β d i E e X :=
  lwp.mupd_mupdAt.trans lwp.mupdAt_trans

theorem lwp.mupdAt_mask_mono (hE : E' ⊆ E) :
    lwp.mupdAt β d i E' e X ⊢ lwp.mupdAt β d i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ %tp %hK %hi Hσ
  imod fupd_mask_subset (β := β) (d := d) hE with Hclose
  imod H $$ %K %h %n %σ %tp %hK %hi Hσ with H
  imodintro
  iapply mupdBase_wand $$ [Hclose] H
  iintro H
  imod H with H
  imod Hclose
  imodintro
  iexact H

/-- An update of a thread at `e` is one at `e` in any evaluation context `K`. -/
theorem lwp.mupdAt_fill (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lwp.mupdAt β d i E e X ⊢ lwp.mupdAt β d i E (fill K e) X := by
  unfold lwp.mupdAt
  iintro H %K₁ %h %n %σ %tp %hK₁ %hi Hσ
  rw [EvContext.fill_comp] at hi
  iapply H $$ %(EvContextOps.comp K₁ K) %h %n %σ %tp %(Language.Context.fillComp K₁ K) %hi Hσ

/-- Custody of the state interpretation: an update of the thread from a model update that is
handed the state interpretation of a pool in which `i` runs `e`, and gives it back with a masked
model update into `X`. -/
theorem lwp.mupdAt_of_stateInterp :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp -∗ fupd β d E ∅ (mupdBase β d n (fupd β d ∅ E'
        iprop(stateInterp σ es tp ∗ mupd β d E' E X)))) ⊢ lwp.mupdAt β d i E e X := by
  unfold lwp.mupdAt mupdFancy
  iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
  iunfold historyTInterp, historyInterp at Hσ
  icases Hσ with ⟨⟨%hh, Ha, Hs⟩, HT⟩
  imod H $$ %K %n %σ₁ %(histEvents h) %tp %hK %hi Hs with H
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hs, HX⟩
  ihave H := mupd_elim E' E X h n σ₁ tp $$ HX [Ha Hs HT]
  · iunfold historyTInterp, historyInterp
    iframe Ha Hs HT
    ipureintro
    exact hh
  iunfold mupdFancy at H
  imod H with H
  imodintro
  imod H with H
  iapply mupdBase_intro
  iexact H

end mupdAt

/-! ## One step of a thread -/

/-- One step of thread `i` running `fill K e₁` under the bound `β` at the decoder `d`, in phases:
the masked update to the empty mask, the model update at the position `n` of the history, the
reducibility of `e₁` and, for every step of it with the events `es`, the progress round of `i` at
the move of the declared fairness assumptions, the physical round to the position `n + 1` and the
masked update back to `E`, which extends the history by the entry of the step. `ν e₂ len efs`
holds after a step to `e₂` that forks the threads `efs` from the id `len`. -/
def lwp.step (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (i : ThreadId) (E : NSet Name) (e₁ : Expr) (ν : Expr → Nat → List Expr → iProp B GF) :
    iProp B GF :=
  iprop(∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat) (σ₁ : State)
    (tp : ThreadPool Expr), ⌜Language.Context (fill (Expr := Expr) K)⌝ →
    ⌜tp[i]? = some (fill K e₁)⌝ →
    historyTInterp β d h n σ₁ tp -∗ fupd β d E ∅ (mupdBase β d n iprop(
      ⌜Reducible (e₁, σ₁)⌝ ∗
      ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
        ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ -∗
        mprog β d n tp.length (Cfg.Crashed (tp, σ₁))
          (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂)) i
          (mphys β d n (n + 1) tp.length (tp.length + efs.length)
            (Cfg.Crashed (tp, σ₁)) (Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂))
            (mupdBase β d (n + 1) (fupd β d ∅ E iprop(
              historyTInterp β d (h ++ [(σ₂, tp.set i (fill K e₂) ++ efs, es)]) (n + 1) σ₂
                (tp.set i (fill K e₂) ++ efs) ∗
              ν e₂ tp.length efs)))))))

section step

variable {i : ThreadId} {E E' : NSet Name} {e e₁ : Expr}
  {ν ν₁ ν₂ ν' : Expr → Nat → List Expr → iProp B GF}

theorem lwp.step_wand :
    (∀ e₂ len efs, ν₁ e₂ len efs -∗ ν₂ e₂ len efs) ⊢
      lwp.step β d i E e₁ ν₁ -∗ lwp.step β d i E e₁ ν₂ := by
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

theorem lwp.step_mono (h : ∀ e₂ len efs, ν₁ e₂ len efs ⊢ ν₂ e₂ len efs) :
    lwp.step β d i E e₁ ν₁ ⊢ lwp.step β d i E e₁ ν₂ :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun e₂ => forall_intro fun len =>
    forall_intro fun efs => wand_intro (emp_sep.1.trans (h e₂ len efs))))).trans
    (sep_comm.1.trans (wand_elim lwp.step_wand))

theorem lwp.step_mask_mono (hE : E' ⊆ E) : lwp.step β d i E' e ν ⊢ lwp.step β d i E e ν := by
  unfold lwp.step
  iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
  imod fupd_mask_subset (β := β) (d := d) hE with Hclose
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

/-- One step under an evaluation context `K`, at a larger mask, when each continuation is carried
into the context. -/
theorem lwp.step_bind (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)]
    (he : toVal e = none) (hE : E' ⊆ E) :
    lwp.step β d i E' e ν ∗ (∀ e₂ len efs, ν e₂ len efs -∗ ν' (fill K e₂) len efs) ⊢
      lwp.step β d i E (fill K e) ν' := by
  unfold lwp.step
  iintro ⟨H, HK⟩ %K₁ %h %n %σ₁ %tp %hK₁ %hi Hσ
  rw [EvContext.fill_comp] at hi
  imod fupd_mask_subset (β := β) (d := d) hE with Hclose
  imod H $$ %(EvContextOps.comp K₁ K) %h %n %σ₁ %tp %(Language.Context.fillComp K₁ K) %hi Hσ
    with H
  isimp only [← EvContext.fill_comp] at H
  imodintro
  imod H with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    exact Language.Context.reducible_fill (fill K) hred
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

theorem lwp.mupdAt_step :
    lwp.mupdAt β d i E e (lwp.step β d i E e ν) ⊣⊢ lwp.step β d i E e ν := by
  refine ⟨?_, lwp.mupdAt_intro⟩
  unfold lwp.mupdAt lwp.step mupdFancy
  iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
  imod H $$ %K %h %n %σ₁ %tp %hK %hi Hσ with H
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hσ, H⟩
  iapply H $$ %K %h %n %σ₁ %tp %hK %hi Hσ

end step

/-! ## The postcondition of a forked thread -/

/-- The postcondition of a forked thread `j` with the postcondition `Φ` of forked threads: it has
terminated. -/
def lwp.liftTerm (j : ThreadId) (Φ : ThreadId → Val → iProp B GF) : Val → iProp B GF :=
  fun v => iprop(Th.done j ∗ Φ j v)

/-- `isplit` on the postcondition of a forked thread. -/
instance lwp.fromSep_liftTerm {j : ThreadId} {Φ : ThreadId → Val → iProp B GF} {v : Val} :
    FromSep (lwp.liftTerm j Φ v) (Th.done j) (Φ j v) := ⟨.rfl⟩

/-- `icases` on the postcondition of a forked thread. -/
instance lwp.intoSep_liftTerm {j : ThreadId} {Φ : ThreadId → Val → iProp B GF} {v : Val} :
    IntoSep (lwp.liftTerm j Φ v) (Th.done j) (Φ j v) := ⟨.rfl⟩

/-- A terminated thread meets the postcondition `True` of a forked thread. -/
theorem lwp.liftTerm_of_done (j : ThreadId) (v : Val) :
    Th.done j ⊢@{iProp B GF} lwp.liftTerm j (fun _ _ => iprop(True)) v := by
  iintro Hd
  isplitl [Hd]
  · iexact Hd
  · itrivial

/-! ## The step functional -/

/-- The step functional of the weakest precondition under the bound `β` at the decoder `d`, for a
family `W` of configurations: at a value, the model update into the postcondition; otherwise one
step of the thread, after which `W` holds of the reduct at the same mask and of every forked
thread `len + j` at the full mask `⊤` with the postcondition of forked threads and its
termination. -/
def lwpPre (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (W : LConf B GF Expr Val → iProp B GF) : LConf B GF Expr Val → iProp B GF
  | (i, E, e, Φ) =>
    match toVal e with
    | some v => mupd β d E E (Φ v)
    | none => lwp.step β d i E e fun e₂ len efs =>
        iprop(W (i, E, e₂, Φ) ∗
          [∗list] j ↦ ef ∈ efs, W (len + j, ⊤, ef, lwp.liftTerm (len + j) L.forkPost))

section lwpPre

variable {W W' : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E E' : NSet Name}
  {e : Expr} {v : Val} {Φ Ψ : Val → iProp B GF}

theorem lwpPre_of_toVal_some (h : toVal e = some v) :
    lwpPre β d W (i, E, e, Φ) = mupd β d E E (Φ v) := by
  simp only [lwpPre, h]

theorem lwpPre_of_toVal_none (h : toVal e = none) :
    lwpPre β d W (i, E, e, Φ) = lwp.step β d i E e fun e₂ len efs =>
      iprop(W (i, E, e₂, Φ) ∗
        [∗list] j ↦ ef ∈ efs, W (len + j, ⊤, ef, lwp.liftTerm (len + j) L.forkPost)) := by
  simp only [lwpPre, h]

theorem lwpPre_monotone : Lattice.Monotone (lwpPre (Expr := Expr) β d) := by
  intro W W' hW ⟨i, E, e, Φ⟩
  change lwpPre β d W (i, E, e, Φ) ⊢ lwpPre β d W' (i, E, e, Φ)
  cases h : toVal e with
  | some v => rw [lwpPre_of_toVal_some h, lwpPre_of_toVal_some h]
  | none =>
    rw [lwpPre_of_toVal_none h, lwpPre_of_toVal_none h]
    exact lwp.step_mono fun _ _ _ => sep_mono (hW _) (BigSepL.bigSepL_mono_of_forall (hW _))

theorem mupdAt_lwpPre (h : toVal e = none) :
    lwp.mupdAt β d i E e (lwpPre β d W (i, E, e, Φ)) ⊢ lwpPre β d W (i, E, e, Φ) := by
  rw [lwpPre_of_toVal_none h]
  exact lwp.mupdAt_step.1

theorem mupd_lwpPre : mupd β d E E (lwpPre β d W (i, E, e, Φ)) ⊢ lwpPre β d W (i, E, e, Φ) := by
  cases h : toVal e with
  | some v =>
    rw [lwpPre_of_toVal_some h]
    exact mupd_trans
  | none => exact lwp.mupd_mupdAt.trans (mupdAt_lwpPre h)

/-- One step carried under an evaluation context `K`, to a larger mask and with a frame `R`, when
the continuation with the frame is carried into the context (`hW`) and the larger family holds
of each forked thread where the first does (`hfork`). -/
theorem lwpPre_bind (K : Ectx) [Language.Context (fill (Expr := Expr) K)] {R : iProp B GF}
    (he : toVal e = none) (hE : E ⊆ E') (hW : ∀ e₂, W (i, E, e₂, Ψ) ∗ R ⊢ W' (i, E', fill K e₂, Φ))
    (hfork : ∀ j ef, W (j, ⊤, ef, lwp.liftTerm j L.forkPost) ⊢
      W' (j, ⊤, ef, lwp.liftTerm j L.forkPost)) :
    lwpPre β d W (i, E, e, Ψ) ∗ R ⊢ lwpPre β d W' (i, E', fill K e, Φ) := by
  rw [lwpPre_of_toVal_none he,
    lwpPre_of_toVal_none (Language.Context.toVal_eq_none_fill (K := fill K) he)]
  iintro ⟨H, HR⟩
  iapply lwp.step_bind K he hE
  isplitl [H]
  · iexact H
  iintro %e₂ %len %efs ⟨HX, Hefs⟩
  isplitl [HX HR]
  · iapply hW
    iframe HX HR
  · iapply BigSepL.bigSepL_mono_of_forall (hfork _ _) $$ Hefs

end lwpPre

/-! ## Rules of any fixed point

`plwp` against the empty call specification is one (`plwp_empty_fp`). -/

section fixedPoint

variable {W : LConf B GF Expr Val → iProp B GF} (hW : ∀ a, W a ⊣⊢ lwpPre β d W a)
variable {i : ThreadId} {E E₁ E₂ : NSet Name} {e : Expr} {v : Val} {Φ : Val → iProp B GF}
include hW

theorem lwpPre_fp_of_toVal_some (h : toVal e = some v) :
    W (i, E, e, Φ) ⊣⊢ mupd β d E E (Φ v) :=
  (hW _).trans (.of_eq (lwpPre_of_toVal_some h))

theorem lwpPre_fp_of_toVal_none (h : toVal e = none) :
    W (i, E, e, Φ) ⊣⊢ lwp.step β d i E e fun e₂ len efs =>
      iprop(W (i, E, e₂, Φ) ∗
        [∗list] j ↦ ef ∈ efs, W (len + j, ⊤, ef, lwp.liftTerm (len + j) L.forkPost)) :=
  (hW _).trans (.of_eq (lwpPre_of_toVal_none h))

theorem lwpPre_fp_value : W (i, E, ofVal v, Φ) ⊣⊢ mupd β d E E (Φ v) :=
  lwpPre_fp_of_toVal_some hW (toVal_coe v)

theorem lwpPre_fp_mupd : mupd β d E E (W (i, E, e, Φ)) ⊢ W (i, E, e, Φ) :=
  (mupd_mono (hW _).1).trans mupd_lwpPre |>.trans (hW _).2

/-- The value case of `lwpPre_fp_atomic`: a value reached at the inner mask `E₂` returns to the
outer mask `E₁` through the history and the temporal interpretation of the step's pool. -/
theorem lwpPre_fp_atomic_value {e₂ : Expr} {v₂ : Val} (h₂ : toVal e₂ = some v₂)
    {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
    {X : iProp B GF} :
    W (i, E₂, e₂, fun v => mupd β d E₂ E₁ (Φ v)) ⊢ historyTInterp β d h n σ tp -∗ X -∗
      fupd β d E₂ ∅ (mupdBase β d n (fupd β d ∅ E₁
        iprop(historyTInterp β d h n σ tp ∗ (W (i, E₁, e₂, Φ) ∗ X)))) := by
  iintro H Hσ HX
  ihave H := (lwpPre_fp_of_toVal_some hW h₂).1 $$ H
  ihave H := mupd_trans $$ H
  ihave H := mupd_elim E₂ E₁ _ h n σ tp $$ H Hσ
  iunfold mupdFancy at H
  imod H with H
  imodintro
  imod H with H
  imodintro
  imod H with ⟨Hσ, HΦ⟩
  imodintro
  iframe Hσ HX
  iapply (lwpPre_fp_of_toVal_some hW h₂).2
  iapply mupd_intro $$ HΦ

/-- At an atomic expression, the mask may change around a fixed point by model updates. -/
theorem lwpPre_fp_atomic [Atomic (State := State) .WeaklyAtomic e] :
    mupd β d E₁ E₂ (W (i, E₂, e, fun v => mupd β d E₂ E₁ (Φ v))) ⊢ W (i, E₁, e, Φ) := by
  cases h : toVal e with
  | some v =>
    refine Entails.trans ?_ (lwpPre_fp_of_toVal_some hW (i := i) (E := E₁) (Φ := Φ) h).2
    refine (mupd_mono ?_).trans (mupd_trans (E₂ := E₂))
    exact (lwpPre_fp_of_toVal_some hW (i := i) (E := E₂) h).1.trans mupd_trans
  | none =>
    refine Entails.trans ?_ (lwpPre_fp_of_toVal_none hW h).2
    refine (mupd_mono (lwpPre_fp_of_toVal_none hW h).1).trans ?_
    unfold lwp.step
    iintro H %K %h %n %σ₁ %tp %hK %hi Hσ
    ihave H := mupd_elim E₁ E₂ _ h n σ₁ tp $$ H Hσ
    iunfold mupdFancy at H
    imod H with H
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
    have hirr : Irreducible (e₂, σ₂) := Atomic.atomic (a := .WeaklyAtomic) hstep
    cases h₂ : toVal e₂ with
    | some v₂ => iapply lwpPre_fp_atomic_value hW h₂ $$ H Hσ Hefs
    | none =>
      -- A reduct that is not a value would step: it is irreducible.
      icases (lwpPre_fp_of_toVal_none hW h₂).1 $$ H with H
      iunfold lwp.step at H
      imod H $$ %K %_ %_ %_ %_ %hK %(List.getElem?_set_append hi) Hσ with H
      imodintro
      imod H with ⟨%hred₂, -⟩
      exact absurd hred₂ (not_reducible_iff_irreducible.2 hirr)

end fixedPoint

/-! ## Rules of any pre-fixed point

`glwp` against any call specification is one, but not a fixed point of `lwpPre`. -/

section preFixedPoint

variable {W : LConf B GF Expr Val → iProp B GF} (hW : ∀ a, lwpPre β d W a ⊢ W a)
variable {i : ThreadId} {E : NSet Name} {e : Expr} {v : Val} {Φ : Val → iProp B GF}
include hW

theorem lwpPre_fold_some (h : toVal e = some v) : mupd β d E E (Φ v) ⊢ W (i, E, e, Φ) :=
  (BiEntails.of_eq (lwpPre_of_toVal_some h)).2.trans (hW _)

theorem lwpPre_fold_none (h : toVal e = none) :
    lwp.step β d i E e (fun e₂ len efs => iprop(W (i, E, e₂, Φ) ∗
      [∗list] j ↦ ef ∈ efs, W (len + j, ⊤, ef, lwp.liftTerm (len + j) L.forkPost))) ⊢
      W (i, E, e, Φ) :=
  (BiEntails.of_eq (lwpPre_of_toVal_none h)).2.trans (hW _)

end preFixedPoint

end Lantana

end
