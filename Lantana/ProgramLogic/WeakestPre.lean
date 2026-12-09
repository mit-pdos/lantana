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

public import NoStepIndex.Fixpoint.GPaco
public import Lantana.ProgramLogic.Fairness
public import Lantana.ProgramLogic.OblForestRules
public import Lantana.ProgramLogic.Notation

/-! # The liveness weakest precondition `lWP`

`lWP⟨r, g⟩ e @ s; i; E {{ Φ }}` is generalized parameterized coinduction (`gpaco`,
`NoStepIndex/Fixpoint/GPaco.lean`) over `lwp.pre`, whose step is `lwp.step`, up to the closure
`lwp.clo` (bind, weakening, model updates, custody of the state interpretation): `r` is usable at
once (`lwp_base`), `g` after a step (`lwp_step_intro`), and loops are proved by `lwp_coind`. The plain
`lWP e @ s; i; E {{ Φ }}` is the greatest fixed point of `lwp.pre` (`lwp_unfold`). Then the
structural and derived rules and the proof-mode instances; see `docs/program-logic.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice

/-- The ghost state of the program logic: the temporal layer, the state interpretation (which
receives the events so far), and the postcondition of forked threads. -/
class LantanaGS (Expr : Type) (State : Type) (Event Val : outParam Type) (GF : WorldSig)
    [Language Expr State Event Val] [Crash Expr State Event Val]
    extends TemporalGS Expr State Event GF, StateInterp Expr State Event GF where
  /-- The postcondition of a forked thread. -/
  forkPost : ThreadId → Val → IProp GF

section Lwp

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [InvGS GF]
  [InvDomain GF]
  [ModelGS Idx GF] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS Expr State Event Val GF]
  [TemporalInterp Expr State Event GF]

/-- One step of `lWP` for thread `i` running `fill K e₁`, in phases (`docs/program-logic.md`, §2),
the progress round at the move of the step under the declared assumptions, the history extended by
the entry of the step with its events `es`; `ν e₂ len efs` holds after a step to `e₂` that forks
the threads `efs` from the id `len`. -/
def lwp.step (s : Stuckness) (i : ThreadId) (E : CoPset) (e₁ : Expr)
    (ν : Expr → Nat → List Expr → IProp GF) : IProp GF :=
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
    {ν₁ ν₂ : Expr → Nat → List Expr → IProp GF} :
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
def lwp.liftTerm (j : ThreadId) (Φ : ThreadId → Val → IProp GF) : Val → IProp GF :=
  fun v => iprop(Th.done j ∗ Φ j v)

/-- One unfolding of `lWP`: the postcondition of a value, or one step after which the thread and
the forked threads continue. -/
def lwp.pre (s : Stuckness)
    (wp : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF)
    (i : ThreadId) (E : CoPset) (e₁ : Expr) (Φ : Val → IProp GF) : IProp GF :=
  match toVal e₁ with
  | some v => iprop(|={E}=>m Φ v)
  | none =>
    lwp.step s i E e₁ fun e₂ len efs =>
      iprop(wp i E e₂ Φ ∗
        [∗list] j ↦ ef ∈ efs, wp (len + j) ⊤ ef (lwp.liftTerm (len + j) L.forkPost))

theorem lwp.pre_mono {s : Stuckness}
    {X Y : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF} :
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
    {X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → IProp GF} {v : Val} (he : toVal e = some v) :
    lwp.pre s X i E e Φ = iprop(|={E}=>m Φ v) := by
  simp only [lwp.pre, he]

theorem lwp.pre_of_toVal_none {s : Stuckness}
    {X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → IProp GF} (he : toVal e = none) :
    lwp.pre s X i E e Φ = lwp.step s i E e fun e₂ len efs =>
      iprop(X i E e₂ Φ ∗
        [∗list] j ↦ ef ∈ efs, X (len + j) ⊤ ef (lwp.liftTerm (len + j) L.forkPost)) := by
  simp only [lwp.pre, he]

/-- A model update at the mask of `lwp.pre` is absorbed. -/
theorem lwp.mupd_pre {s : Stuckness}
    {X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → IProp GF} : (|={E}=>m lwp.pre s X i E e Φ) ⊢ lwp.pre s X i E e Φ := by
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
    {X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → IProp GF} : lwp.pre s₁ X i E e Φ ⊢ lwp.pre s₂ X i E e Φ := by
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

namespace lwp.Internal

/-- The arguments of `lWP`, uncurried. -/
abbrev Args := ThreadId × CoPset × Expr × (Val → IProp GF)

/-- `lwp.pre` on the uncurried arguments. -/
abbrev pre' (s : Stuckness) (X : Args (Expr := Expr) (Val := Val) (GF := GF) → IProp GF) :
    Args (Expr := Expr) (Val := Val) (GF := GF) → IProp GF
  | (i, E, e, Φ) => lwp.pre s (fun i E e Φ => X (i, E, e, Φ)) i E e Φ

theorem pre'_mono (s : Stuckness) :
    Lattice.Monotone (pre' (Expr := Expr) (Val := Val) (GF := GF) s) :=
  fun X Y h => Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
    iintro HX
    iapply lwp.pre_mono $$ [] HX
    iintro !> %i %E %e %Φ H
    iapply (Lattice.pi_le_iff_entails.1 h (i, E, e, Φ)) $$ H

theorem pre'_stuck_mono {s₁ s₂ : Stuckness} (hs : s₁ ≤ s₂)
    (X : Args (Expr := Expr) (Val := Val) (GF := GF) → IProp GF) : pre' s₁ X ≤ pre' s₂ X :=
  fun ⟨_, _, _, _⟩ => lwp.pre_stuck_mono hs

end lwp.Internal

namespace lwp

open Internal

/-- Coinduction hypotheses: families of propositions on the arguments of `lWP`. -/
abbrev Hyp (Expr Val : Type) (GF : WorldSig) :=
  Args (Expr := Expr) (Val := Val) (GF := GF) → IProp GF

/-! ### The closure -/

/-- Bind: `W (i, E', e, Ψ)` for `E' ⊆ E`, every value of `Ψ` continuing in the context `K` at `E`,
gives `(i, E, fill K e, Φ)`. -/
def bindClo (W : Hyp Expr Val GF) : Hyp Expr Val GF
  | (i, E, e', Φ) => iprop(∃ (K : Ectx) (E' : CoPset) (e : Expr) (Ψ : Val → IProp GF),
      ⌜Language.Context (fill (Expr := Expr) K) ∧ e' = fill K e ∧ E' ⊆ E⌝ ∗ W (i, E', e, Ψ) ∗
        ∀ v, Ψ v -∗ W (i, E, fill K ((v : Val) : Expr), Φ))

/-- Weakening: `W (i, E', e, Ψ)` for `E' ⊆ E`, every value of `Ψ` updating into `Φ` at `E`, gives
`(i, E, e, Φ)`. -/
def weakenClo (W : Hyp Expr Val GF) : Hyp Expr Val GF
  | (i, E, e, Φ) => iprop(∃ (E' : CoPset) (Ψ : Val → IProp GF), ⌜E' ⊆ E⌝ ∗ W (i, E', e, Ψ) ∗
      ∀ v, Ψ v ={E}=∗m Φ v)

/-- A model update at the mask of the judgment. -/
def mupdClo (W : Hyp Expr Val GF) : Hyp Expr Val GF
  | (i, E, e, Φ) => iprop(|={E}=>m W (i, E, e, Φ))

/-- Custody of the state interpretation (the premise of `lwp_stateInterp_mupd_gen`). -/
def stateInterpClo (W : Hyp Expr Val GF) : Hyp Expr Val GF
  | (i, E, e, Φ) => iprop(⌜toVal e = none⌝ ∗ ∃ E' : CoPset,
      ∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
        ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
        stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
          stateInterp σ es tp ∗ |={E',E}=>m W (i, E, e, Φ))

/-- The closure of `lWP`. -/
def clo (W : Hyp Expr Val GF) : Hyp Expr Val GF :=
  bindClo W ⊔ weakenClo W ⊔ mupdClo W ⊔ stateInterpClo W

section closure

variable {W : Hyp Expr Val GF} {i : ThreadId} {E E' : CoPset} {e : Expr} {Φ Ψ : Val → IProp GF}

omit [InvGS GF] [InvDomain GF] [Crash Expr State Event Val] L in
theorem bindClo_monotone : Lattice.Monotone (bindClo (Expr := Expr) (Val := Val) (GF := GF)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
      sep_mono_right <| sep_mono (h _) <| forall_mono fun _ => wand_mono_right (h _)

omit [Fairness.Assumptions Idx Expr State] in
theorem weakenClo_monotone : Lattice.Monotone (weakenClo (Expr := Expr) (Val := Val) (GF := GF)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    exists_mono fun _ => exists_mono fun _ => sep_mono_right <| sep_mono_left (h _)

omit [Fairness.Assumptions Idx Expr State] in
theorem mupdClo_monotone : Lattice.Monotone (mupdClo (Expr := Expr) (Val := Val) (GF := GF)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ => mupd_mono (h _)

omit [Fairness.Assumptions Idx Expr State] in
theorem stateInterpClo_monotone :
    Lattice.Monotone (stateInterpClo (Expr := Expr) (Val := Val) (GF := GF)) :=
  fun _ _ h => Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ =>
    sep_mono_right <| exists_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
      forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => imp_mono_right <|
        imp_mono_right <| wand_mono_right <| fupd_mono <| mupdBase_mono <| fupd_mono <|
          sep_mono_right <| mupd_mono (h _)

omit [Fairness.Assumptions Idx Expr State] in
theorem clo_monotone : Lattice.Monotone (clo (Expr := Expr) (Val := Val) (GF := GF)) :=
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

omit [InvGS GF] [InvDomain GF] [Crash Expr State Event Val] L in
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

/-! ### Weak compatibility: one step of each part -/

section compatible

variable {s : Stuckness} {W : Hyp Expr Val GF} {r g : Hyp Expr Val GF}

theorem le_gupaco_apply (a : Args) : W a ⊢ Lattice.gupaco (pre' s) clo W a :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base a

theorem pre_le_gupaco_apply (a : Args) : pre' s W a ⊢ Lattice.gupaco (pre' s) clo W a :=
  Lattice.pi_le_iff_entails.1
    (Lattice.le_trans (pre'_mono s Lattice.gpaco_base) (Lattice.gpaco_step (pre'_mono s))) a

theorem pre_le_pre_gupaco_apply (a : Args) :
    pre' s W a ⊢ pre' s (Lattice.gupaco (pre' s) clo W) a :=
  Lattice.pi_le_iff_entails.1 (pre'_mono s Lattice.gpaco_base) a

/-- A part of the closure applied to the judgment is absorbed by it. -/
theorem clo_gpaco_apply {part : Hyp Expr Val GF → Hyp Expr Val GF}
    (hpart : ∀ X, part X ≤ clo X) (a : Args) :
    part (Lattice.gpaco (pre' s) clo r g) a ⊢ Lattice.gpaco (pre' s) clo r g a :=
  Lattice.pi_le_iff_entails.1 (Lattice.le_trans (hpart _) (Lattice.clo_gpaco_le clo_monotone)) a

theorem clo_gupaco_apply {part : Hyp Expr Val GF → Hyp Expr Val GF}
    (hpart : ∀ X, part X ≤ clo X) (a : Args) :
    part (Lattice.gupaco (pre' s) clo W) a ⊢ Lattice.gupaco (pre' s) clo W a :=
  clo_gpaco_apply hpart a

theorem bindClo_pre (a : Args) :
    bindClo (pre' s W) a ⊢ pre' s (Lattice.gupaco (pre' s) clo W) a := by
  obtain ⟨i, E, e', Φ⟩ := a
  dsimp only [bindClo, pre']
  iintro ⟨%K, %E', %e, %Ψ, %⟨hK, he, hE⟩, H, HK⟩
  subst he
  cases hv : toVal e with
  | some v =>
    obtain rfl := Iris.ProgramLogic.ToVal.coe_of_toVal_eq_some hv
    iapply lwp.mupd_pre
    icases (BIBase.BiEntails.of_eq (lwp.pre_of_toVal_some hv)).1 $$ H with H
    imod mupd_mask_mono hE $$ H with H
    imodintro
    iapply pre_le_pre_gupaco_apply (i, E, fill K ((v : Val) : Expr), Φ)
    iapply HK $$ H
  | none =>
    rw [lwp.pre_of_toVal_none (hK.toVal_eq_none_fill hv)]
    icases (BIBase.BiEntails.of_eq (lwp.pre_of_toVal_none hv)).1 $$ H with H
    unfold lwp.step
    iintro %K₁ %h %n %σ₁ %tp %hK₁ %hi Hσ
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
    obtain ⟨e₂', rfl, hstep'⟩ := hK.primStep_fill_inv hv hstep
    ispecialize H $$ %es %e₂' %σ₂ %efs %hstep'
    iapply mprog_wand $$ [HK Hclose] H
    iintro H
    iapply mphys_wand $$ [HK Hclose] H
    iintro H
    iapply mupdBase_wand $$ [HK Hclose] H
    iintro H
    imod H with ⟨Hσ, H, Hefs⟩
    imod Hclose
    imodintro
    iframe Hσ
    isplitl [H HK]
    · iapply clo_gupaco_apply (fun _ => bindClo_le_clo)
      iapply bindClo_intro K hK hE
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iintro %v HΨ
        iapply pre_le_gupaco_apply
        iapply HK $$ HΨ
    · iapply BigSepL.bigSepL_mono_of_forall (le_gupaco_apply _)
      iexact Hefs

theorem weakenClo_pre (a : Args) :
    weakenClo (pre' s W) a ⊢ pre' s (Lattice.gupaco (pre' s) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  dsimp only [weakenClo, pre']
  iintro ⟨%E', %Ψ, %hE, H, HK⟩
  cases hv : toVal e with
  | some v =>
    icases (BIBase.BiEntails.of_eq (lwp.pre_of_toVal_some hv)).1 $$ H with H
    iapply (BIBase.BiEntails.of_eq (lwp.pre_of_toVal_some hv)).2
    imod mupd_mask_mono hE $$ H with H
    iapply HK $$ H
  | none =>
    icases (BIBase.BiEntails.of_eq (lwp.pre_of_toVal_none hv)).1 $$ H with H
    iapply (BIBase.BiEntails.of_eq (lwp.pre_of_toVal_none hv)).2
    unfold lwp.step
    iintro %K %h %n %σ₁ %tp %hK %hi Hσ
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
    iapply mprog_wand $$ [HK Hclose] H
    iintro H
    iapply mphys_wand $$ [HK Hclose] H
    iintro H
    iapply mupdBase_wand $$ [HK Hclose] H
    iintro H
    imod H with ⟨Hσ, H, Hefs⟩
    imod Hclose
    imodintro
    iframe Hσ
    isplitl [H HK]
    · iapply clo_gupaco_apply (fun _ => weakenClo_le_clo)
      iapply weakenClo_intro hE
      isplitl [H]
      · iapply le_gupaco_apply
        iexact H
      · iexact HK
    · iapply BigSepL.bigSepL_mono_of_forall (le_gupaco_apply _)
      iexact Hefs

theorem mupdClo_pre (a : Args) :
    mupdClo (pre' s W) a ⊢ pre' s (Lattice.gupaco (pre' s) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact lwp.mupd_pre.trans (pre_le_pre_gupaco_apply (i, E, e, Φ))

theorem stateInterpClo_pre (a : Args) :
    stateInterpClo (pre' s W) a ⊢ pre' s (Lattice.gupaco (pre' s) clo W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  refine Entails.trans ?_ (pre_le_pre_gupaco_apply (i, E, e, Φ))
  dsimp only [stateInterpClo, pre']
  iintro ⟨%he, %E', H⟩
  rw [lwp.pre_of_toVal_none he]
  unfold lwp.step
  iintro %K %h %n %σ₁ %tp %hK %hi Hσ
  iunfold historyTInterp, historyInterp at Hσ
  icases Hσ with ⟨⟨%hh, Ha, Hs⟩, HT⟩
  imod H $$ %K %n %σ₁ %(histEvents h) %tp %hK %hi Hs with H
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hs, Hwp⟩
  imod mupd_elim (h := h) (n := n) (σ := σ₁) (tp := tp) $$ Hwp [Ha Hs HT] with H
  · iunfold historyTInterp, historyInterp
    iframe Ha Hs HT
    ipureintro
    exact hh
  imodintro
  imod H with H
  iapply fupd_mupdBase_elim
  imod H with ⟨Hσ, Hwp⟩
  iapply Hwp $$ %K %h %n %σ₁ %tp %hK %hi Hσ

/-- The closure is weakly compatible with the step functional. -/
theorem clo_wcompatible (s : Stuckness) :
    Lattice.WCompatible (pre' s) (clo (Expr := Expr) (Val := Val) (GF := GF)) :=
  Lattice.wcompatible_sup (clo₁ := fun W => bindClo W ⊔ weakenClo W ⊔ mupdClo W)
    (clo₂ := stateInterpClo)
    (fun _ _ h => Lattice.sup_le_sup (Lattice.sup_le_sup (bindClo_monotone h)
      (weakenClo_monotone h)) (mupdClo_monotone h))
    stateInterpClo_monotone
    (fun _ => Lattice.sup_le (Lattice.sup_le (fun a => bindClo_pre a) (fun a => weakenClo_pre a))
      (fun a => mupdClo_pre a))
    (fun _ a => stateInterpClo_pre a)

end compatible

/-- `lWP` with the coinduction hypotheses `r`, usable at once, and `g`, usable after a step. -/
def gen (s : Stuckness) (r g : Hyp Expr Val GF) (i : ThreadId) (E : CoPset) (e : Expr)
    (Φ : Val → IProp GF) : IProp GF :=
  Lattice.gpaco (pre' s) clo r g (i, E, e, Φ)

end lwp

instance instLwp : Lwp (IProp GF) Expr Val Stuckness ThreadId (lwp.Hyp Expr Val GF) where
  lwp r g s := lwp.gen s r g
  noHyp := ⊥

/-! ## The defining equations and coinduction -/

section Coind
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → IProp GF}
  {r g r' g' : lwp.Hyp Expr Val GF}

theorem lwp_unfold :
    lWP e @ s; i; E {{ Φ }} ⊣⊢ lwp.pre s (fun i E e Φ => lWP e @ s; i; E {{ Φ }}) i E e Φ :=
  BIBase.BiEntails.of_eq <| congrFun (Lattice.gpaco_bot_unfold (lwp.Internal.pre'_mono s)
    (lwp.clo_wcompatible s)) (i, E, e, Φ)

/-- A step of `lwp.pre`, after which the hypothesis `g` is usable. -/
theorem lwp_step_intro :
    lwp.pre s (fun i E e Φ => lWP⟨g, g⟩ e @ s; i; E {{ Φ }}) i E e Φ ⊢
      lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_step (lwp.Internal.pre'_mono s)) (i, E, e, Φ)

theorem lwp_base : r (i, E, e, Φ) ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 Lattice.gpaco_base (i, E, e, Φ)

/-- The plain `lWP` holds at any hypotheses. -/
theorem lwp_plain : lWP e @ s; i; E {{ Φ }} ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone (lwp.Internal.pre'_mono s)
    (Lattice.bot_le r) (Lattice.bot_le g)) (i, E, e, Φ)

theorem lwp_hyp_mono (hr : ∀ a, r a ⊢ r' a) (hg : ∀ a, g a ⊢ g' a) :
    lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP⟨r', g'⟩ e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_monotone (lwp.Internal.pre'_mono s) hr hg)
    (i, E, e, Φ)

/-- Coinduction over a family with its threads and masks: the configurations of `I x` satisfy
`lWP⟨r, g⟩` if they satisfy `lWP⟨r, g'⟩` at every `g' ≥ g` that holds of them. -/
theorem lwp_coind_gen {A : Type _} {I : A → IProp GF} {i : A → ThreadId} {E : A → CoPset}
    {e : A → Expr} {Φ : A → Val → IProp GF} :
    □ (∀ g' : lwp.Hyp Expr Val GF, □ (∀ a, g a -∗ g' a) -∗
        □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} := by
  suffices h : ∀ P : IProp GF, (P ⊢ ∀ g' : lwp.Hyp Expr Val GF, □ (∀ a, g a -∗ g' a) -∗
      □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) →
      □ P ⊢ ∀ x, I x -∗ lWP⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} from h _ .rfl
  intro P hP
  have key := Lattice.gpaco_cofix (F := lwp.Internal.pre' s) (clo := lwp.clo) (r := r) (g := g)
    (l := fun a => iprop(∃ y, ⌜a = (i y, E y, e y, Φ y)⌝ ∗ □ P ∗ I y))
    (lwp.Internal.pre'_mono s) lwp.clo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2 fun a => by
      change _ ⊢ lWP⟨r, g'⟩ a.2.2.1 @ s; a.1; a.2.1 {{ a.2.2.2 }}
      iintro ⟨%y, %ha, #HP, HI⟩
      subst ha
      iapply hP $$ HP %g' [] [] %y HI
      · iintro !> %a Ha
        iapply (Lattice.pi_le_iff_entails.1 hg a)
        iexact Ha
      · iintro !> %z HI
        iapply (Lattice.pi_le_iff_entails.1 hl (i z, E z, e z, Φ z))
        iexists z
        isplitr
        · ipureintro
          rfl
        isplitl []
        · iexact HP
        · iexact HI
  have key' : ∀ x, _ ⊢ lWP⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} := fun x =>
    Lattice.pi_le_iff_entails.1 key (i x, E x, e x, Φ x)
  iintro #HP %x HI
  iapply key'
  iexists x
  isplitr
  · ipureintro
    rfl
  isplitl []
  · iexact HP
  · iexact HI

/-- Coinduction: the configurations `(i, E, e x, Φ x)` for `I x` satisfy `lWP⟨r, g⟩` if they
satisfy `lWP⟨r, g'⟩` at every `g' ≥ g` that holds of them. -/
theorem lwp_coind {A : Type _} {I : A → IProp GF} {e : A → Expr} {Φ : A → Val → IProp GF} :
    □ (∀ g' : lwp.Hyp Expr Val GF, □ (∀ a, g a -∗ g' a) -∗
        □ (∀ x, I x -∗ g' (i, E, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP⟨r, g'⟩ (e x) @ s; i; E {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP⟨r, g⟩ (e x) @ s; i; E {{ Φ x }} := by
  have h := lwp_coind_gen (s := s) (r := r) (g := g) (I := I) (i := fun _ => i) (E := fun _ => E)
    (e := e) (Φ := Φ)
  exact h

/-- Coinduction with `g ≤ g'` as a fact, so that the judgments of the context at `g` can be
restated at `g'` by `lwp_hyp_mono`. -/
theorem lwp_coind_le {A : Type _} {I : A → IProp GF} {e : A → Expr} {Φ : A → Val → IProp GF} :
    □ (∀ g' : lwp.Hyp Expr Val GF, ⌜g ≤ g'⌝ -∗
        □ (∀ x, I x -∗ g' (i, E, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP⟨r, g'⟩ (e x) @ s; i; E {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP⟨r, g⟩ (e x) @ s; i; E {{ Φ x }} := by
  suffices h : ∀ P : IProp GF, (P ⊢ ∀ g' : lwp.Hyp Expr Val GF, ⌜g ≤ g'⌝ -∗
      □ (∀ x, I x -∗ g' (i, E, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP⟨r, g'⟩ (e x) @ s; i; E {{ Φ x }}) →
      □ P ⊢ ∀ x, I x -∗ lWP⟨r, g⟩ (e x) @ s; i; E {{ Φ x }} from h _ .rfl
  intro P hP
  have key := Lattice.gpaco_cofix (F := lwp.Internal.pre' s) (clo := lwp.clo) (r := r) (g := g)
    (l := fun a => iprop(∃ y, ⌜a = (i, E, e y, Φ y)⌝ ∗ □ P ∗ I y))
    (lwp.Internal.pre'_mono s) lwp.clo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2 fun a => by
      change _ ⊢ lWP⟨r, g'⟩ a.2.2.1 @ s; a.1; a.2.1 {{ a.2.2.2 }}
      iintro ⟨%y, %ha, #HP, HI⟩
      subst ha
      iapply hP $$ HP %g' [] [] %y HI
      · ipureintro
        exact hg
      · iintro !> %z HI
        iapply (Lattice.pi_le_iff_entails.1 hl (i, E, e z, Φ z))
        iexists z
        isplitr
        · ipureintro
          rfl
        isplitl []
        · iexact HP
        · iexact HI
  have key' : ∀ x, _ ⊢ lWP⟨r, g⟩ (e x) @ s; i; E {{ Φ x }} := fun x =>
    Lattice.pi_le_iff_entails.1 key (i, E, e x, Φ x)
  iintro #HP %x HI
  iapply key'
  iexists x
  isplitr
  · ipureintro
    rfl
  isplitl []
  · iexact HP
  · iexact HI

/-- Coinduction for the plain `lWP`: a family that steps into itself or into `lWP` is below
`lWP`. -/
theorem lwp_coind_plain (Ψ : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF)
    (h : ∀ i E e Φ, Ψ i E e Φ ⊢
      lwp.pre s (fun i E e Φ => iprop(Ψ i E e Φ ∨ lWP e @ s ; i ; E {{ Φ }})) i E e Φ) :
    Ψ i E e Φ ⊢ lWP e @ s; i; E {{ Φ }} := by
  let F := lwp.Internal.pre' (Expr := Expr) (Val := Val) (GF := GF) s
  let X : lwp.Hyp Expr Val GF := fun a => Ψ a.1 a.2.1 a.2.2.1 a.2.2.2
  let Y : lwp.Hyp Expr Val GF := fun a =>
    iprop(Ψ a.1 a.2.1 a.2.2.1 a.2.2.2 ∨ lWP a.2.2.1 @ s; a.1; a.2.1 {{ a.2.2.2 }})
  have hF : Lattice.Monotone F := lwp.Internal.pre'_mono s
  have hgfp : Lattice.gpaco F lwp.clo ⊥ ⊥ ≤ Lattice.gfp F :=
    Lattice.gpaco_init hF (lwp.clo_wcompatible s)
  have hY : Y ≤ X ⊔ Lattice.gfp F := fun a =>
    or_elim (Lattice.pi_le_iff_entails.1 (Lattice.le_sup_left (x := X)) a)
      ((Lattice.pi_le_iff_entails.1 hgfp a).trans
        (Lattice.pi_le_iff_entails.1 (Lattice.le_sup_right (y := Lattice.gfp F)) a))
  have hX : X ≤ F (X ⊔ Lattice.gfp F) := fun ⟨i, E, e, Φ⟩ =>
    (h i E e Φ).trans (Lattice.pi_le_iff_entails.1 (hF hY) (i, E, e, Φ))
  exact (Lattice.pi_le_iff_entails.1 (Lattice.gfp_coind_strong hF hX) (i, E, e, Φ)).trans
    (Lattice.pi_le_iff_entails.1 (Lattice.gfp_le_gpaco (clo := lwp.clo) (r := ⊥) (g := ⊥) hF)
      (i, E, e, Φ))

end Coind

/-! ## Structural rules -/

section Rules
variable {s s₁ s₂ : Stuckness} {i : ThreadId} {E E₁ E₂ : CoPset} {e : Expr}
  {Φ Ψ : Val → IProp GF} {P : IProp GF} {r g : lwp.Hyp Expr Val GF}

theorem fupd_lwp : (|={E}=> lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (fupd_mupd E E _).trans (lwp.clo_gpaco_apply (fun _ => lwp.mupdClo_le_clo) (i, E, e, Φ))

theorem mupd_lwp : (|={E}=>m lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  lwp.clo_gpaco_apply (fun _ => lwp.mupdClo_le_clo) (i, E, e, Φ)

/-- Custody of the state interpretation, with a second mask: before a step of thread `i`, a base
model update at the current position is handed the state interpretation, at the current state,
events so far and pool, in which `i` runs `e`, and returns it at the mask `E'` with the weakest
precondition under a model update from `E'` back to `E`. -/
theorem lwp_stateInterp_mupd_gen {E' : CoPset} (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢
      lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp.stateInterpClo_intro (W := Lattice.gpaco (lwp.Internal.pre' s) lwp.clo r g) he).trans
    (lwp.clo_gpaco_apply (fun _ => lwp.stateInterpClo_le_clo) (i, E, e, Φ))

/-- Custody of the state interpretation: before a step of thread `i`, a base model update at the
current position is handed the state interpretation, at the current state, events so far and
pool, in which `i` runs `e`, and returns it with the weakest precondition. -/
theorem lwp_stateInterp_mupd (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E}=>
        stateInterp σ es tp ∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) ⊢
      lWP⟨r, g⟩ e @ s; i; E {{ Φ }} := by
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

theorem lwp_value_mupd' {v : Val} : lWP (v : Expr) @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v := by
  simp [(lwp_unfold (e := (v : Expr))).to_eq, lwp.pre]

theorem lwp_strong_mono_mupd (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lWP⟨r, g⟩ e @ s₁; i; E₁ {{ Φ }} ⊢ (∀ v, Φ v ={E₂}=∗m Ψ v) -∗ lWP⟨r, g⟩ e @ s₂; i; E₂ {{ Ψ }} :=
  wand_intro <| (sep_mono_left (Lattice.pi_le_iff_entails.1
    (Lattice.gpaco_mono_gen (lwp.Internal.pre'_stuck_mono hs)) (i, E₁, e, Φ))).trans <|
    (lwp.weakenClo_intro hE).trans
      (lwp.clo_gpaco_apply (fun _ => lwp.weakenClo_le_clo) (i, E₂, e, Ψ))

theorem lwp_strong_mono (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lWP⟨r, g⟩ e @ s₁; i; E₁ {{ Φ }} ⊢
      (∀ v, Φ v ={E₂}=∗ Ψ v) -∗ lWP⟨r, g⟩ e @ s₂; i; E₂ {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_strong_mono_mupd hs hE $$ H
  iintro %v Hv
  iapply fupd_mupd
  iapply HΦ $$ Hv

theorem lwp_mupd : lWP⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m Φ v }} ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_value_mupd_of_toVal {v : Val} (he : toVal e = some v) :
    lWP e @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v := by
  simp [(lwp_unfold (e := e)).to_eq, lwp.pre, he]

theorem lwp_value_mupd {v : Val} [h : Language.IntoVal e v] :
    lWP e @ s; i; E {{ Φ }} ⊣⊢ |={E}=>m Φ v := by
  obtain ⟨rfl⟩ := h
  exact lwp_value_mupd'

/-- The introduction direction of `lwp_value_mupd_of_toVal`, at any hypotheses. -/
theorem lwp_value_mupd_intro_of_toVal {v : Val} (he : toVal e = some v) :
    (|={E}=>m Φ v) ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (BIBase.Entails.of_eq (lwp.pre_of_toVal_some he).symm).trans lwp_step_intro

/-- The introduction direction of `lwp_value_mupd'`, at any hypotheses. -/
theorem lwp_value_mupd_intro' {v : Val} : (|={E}=>m Φ v) ⊢ lWP⟨r, g⟩ (v : Expr) @ s; i; E {{ Φ }} :=
  lwp_value_mupd_intro_of_toVal (Iris.ProgramLogic.ToVal.toVal_coe v)

/-- The introduction direction of `lwp_value_mupd`, at any hypotheses. -/
theorem lwp_value_mupd_intro {v : Val} [h : Language.IntoVal e v] :
    (|={E}=>m Φ v) ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  obtain ⟨rfl⟩ := h
  exact lwp_value_mupd_intro'

theorem lwp_value' {v : Val} : Φ v ⊢ lWP⟨r, g⟩ (v : Expr) @ s; i; E {{ Φ }} :=
  mupd_intro.trans lwp_value_mupd_intro'

theorem lwp_value {v : Val} [Language.IntoVal e v] : Φ v ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  mupd_intro.trans lwp_value_mupd_intro

/-- The value case of `lwp_atomic_mupd`. -/
private theorem lwp_atomic_value {e₂ : Expr} {v₂ : Val} (he₂ : toVal e₂ = some v₂)
    {h : List (HistEntry Expr State Event)} {n : Nat} {σ : State} {tp : ThreadPool Expr}
    {X : IProp GF} :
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
      lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  refine Entails.trans ?_ lwp_plain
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

theorem lwp_bind (K : Ectx) [hK : Language.Context (fill (Expr := Expr) K)] :
    lWP⟨r, g⟩ e @ s; i; E {{ v, lWP⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans <|
    (lwp.bindClo_intro K hK Std.LawfulSet.subset_refl).trans
      (lwp.clo_gpaco_apply (fun _ => lwp.bindClo_le_clo) (i, E, fill K e, Φ))

theorem lwp_bind_step (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lWP⟨r, g⟩ e @ s; i; E {{ v,
      |={E}=>m lWP⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_bind K
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply mupd_lwp $$ Hv

theorem lwp_bind_mupd (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    (|={E}=>m lWP⟨r, g⟩ e @ s; i; E {{ v,
      |={E}=>m lWP⟨r, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }}) ⊢
      |={E}=>m lWP⟨r, g⟩ (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply lwp_bind_step K $$ H

theorem mupd_lwp_mupd :
    (|={E}=>m lWP⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m Φ v }}) ⊢
      |={E}=>m lWP⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply lwp_mupd $$ H

/-! ## Derived rules -/

theorem lwp_fupd : lWP⟨r, g⟩ e @ s; i; E {{ v, |={E}=> Φ v }} ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

/-- For an atomic expression, the masks may change around it; the premise is plain. -/
theorem lwp_atomic [Language.Atomic ↑s e] :
    (|={E₁,E₂}=> lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=> Φ v }}) ⊢ lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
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
    (|={E₁,E₂}=>m |={E₂,E₁}=>m P) ∗ lWP⟨r, g⟩ e @ s; i; E₂ {{ v, P -∗ |={E₁}=>m Φ v }} ⊢
      lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  iintro ⟨HP, H⟩
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwp_step_fupd (_ : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> P) ∗ lWP⟨r, g⟩ e @ s; i; E₂ {{ v, P ={E₁}=∗ Φ v }} ⊢
      lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }} := by
  iintro ⟨HP, H⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwp_mono (h : ∀ v, Φ v ⊢ Ψ v) :
    lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply h $$ Hv

theorem lwp_stuck_mono (hs : s₁ ≤ s₂) :
    lWP⟨r, g⟩ e @ s₁; i; E {{ Φ }} ⊢ lWP⟨r, g⟩ e @ s₂; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono hs Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_stuck_weaken : lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP⟨r, g⟩ e @ i; E ?{{ Φ }} :=
  lwp_stuck_mono (by cases s <;> simp [LE.le])

theorem lwp_mask_mono (hE : E₁ ⊆ E₂) :
    lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }} ⊢ lWP⟨r, g⟩ e @ s; i; E₂ {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_frame_left {R : IProp GF} :
    R ∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP⟨r, g⟩ e @ s; i; E {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwp_frame_right {R : IProp GF} :
    lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ∗ R ⊢ lWP⟨r, g⟩ e @ s; i; E {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwp_frame_step_left {R : IProp GF} (he : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> R) ∗ lWP⟨r, g⟩ e @ s; i; E₂ {{ Φ }} ⊢
      lWP⟨r, g⟩ e @ s; i; E₁ {{ v, R ∗ Φ v }} := by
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

theorem lwp_frame_step_right {R : IProp GF} (he : toVal e = none) (hE : E₂ ⊆ E₁) :
    lWP⟨r, g⟩ e @ s; i; E₂ {{ Φ }} ∗ (|={E₁,E₂}=> |={E₂,E₁}=> R) ⊢
      lWP⟨r, g⟩ e @ s; i; E₁ {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_mono (fun _ => sep_comm.mp)
  iapply lwp_frame_step_left he hE
  iframe

theorem lwp_frame_step_left' {R : IProp GF} (he : toVal e = none) :
    R ∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP⟨r, g⟩ e @ s; i; E {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_frame_step_left he Std.LawfulSet.subset_refl
  iframe

theorem lwp_frame_step_right' {R : IProp GF} (he : toVal e = none) :
    lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ∗ R ⊢ lWP⟨r, g⟩ e @ s; i; E {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_frame_step_right he Std.LawfulSet.subset_refl
  iframe

theorem lwp_wand :
    lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ (∀ v, Φ v -∗ Ψ v) -∗ lWP⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply HΦ $$ Hv

theorem lwp_wand_left :
    (∀ v, Φ v -∗ Ψ v) ∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro ⟨HΦ, H⟩
  iapply lwp_wand $$ H HΦ

theorem lwp_wand_right :
    lWP⟨r, g⟩ e @ s; i; E {{ Φ }} ∗ (∀ v, Φ v -∗ Ψ v) ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Ψ }} := by
  iintro ⟨H, HΦ⟩
  iapply lwp_wand $$ H HΦ

theorem lwp_frame_wand {R : IProp GF} :
    R ⊢ lWP⟨r, g⟩ e @ s; i; E {{ v, R -∗ Φ v }} -∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro HR H
  iapply lwp_wand $$ H
  iintro %v HΦ
  iapply HΦ $$ HR

end Rules

/-! ## Proof-mode instances -/

section ProofMode

variable {s : Stuckness} {i : ThreadId} {E E₁ E₂ : CoPset} {e : Expr}
  {Φ Ψ : Val → IProp GF} {P R : IProp GF} {r g : lwp.Hyp Expr Val GF}

instance frameLwp {p : Bool} [H : ∀ v, FrameInstantiateExistDisabled p R (Φ v) (Ψ v)] :
    Frame p R (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) (lWP⟨r, g⟩ e @ s; i; E {{ Ψ }}) where
  frame := lwp_frame_left.trans (lwp_mono fun v => (H v).frame_instantiatiate_exist_disabled.frame)

instance (priority := default + 10) elimModalFupdLwp {p io} :
    ElimModal True p io false iprop(|={E}=> P) P (lWP⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans (fupd_wand_right.trans fupd_lwp)

instance elimModalBupdLwp {p io} :
    ElimModal True p io false iprop(|==> P) P (lWP⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_mono (fupd_of_bupd (E := E)))).trans
    ((elimModalFupdLwp (p := p) (io := io)).elim_modal trivial)

instance (priority := default + 10) elimModalMupdLwp {p io} :
    ElimModal True p io false (|={E}=>m P) P (lWP⟨r, g⟩ e @ s; i; E {{ Φ }})
      (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_lwp

/-- The error message for a non-mask-changing update at a mask other than the goal's. -/
instance (priority := low) elimModalFupdLwp_wrongMask {p io} :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
Use `iapply fupd_lwp; imod (fupd_mask_subseteq E₂)` to adjust the mask of your goal to `E₂`")
      p io false iprop(|={E₂}=> P) iprop(False) (lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }}) iprop(False) where
  elim_modal := nofun

/-- A mask-changing update before an atomic expression: the goal becomes a plain `lWP` at the
update's final mask. -/
instance elimModalFupdLwpAtomic {p io} :
    ElimModal (Language.Atomic ↑s e) p io false iprop(|={E₁,E₂}=> P) P
      (lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }}) (lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=> Φ v }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans
    (fupd_wand_right.trans lwp_atomic)

/-- A mask-changing model update before an atomic expression: the goal becomes a plain `lWP` at
the update's final mask. -/
instance elimModalMupdLwpAtomic {p io} :
    ElimModal (Language.Atomic ↑s e) p io false (|={E₁,E₂}=>m P) P
      (lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }}) (lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans lwp_atomic_mupd

/-- Error message for a mask-changing update in front of a non-atomic expression. -/
instance (priority := low) elimModalFupdLwpAtomic_wrongMask {E₂' : CoPset} {p io} :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
Use `imod (fupd_mask_subseteq E₂)` to adjust the mask of your goal to `E₂`")
      p io false iprop(|={E₂,E₂'}=> P) iprop(False) (lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
      iprop(False) where
  elim_modal := nofun

instance addModalFupdLwp : AddModal iprop(|={E}=> P) P (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  add_modal := fupd_wand_right.trans fupd_lwp

instance addModalMupdLwp : AddModal (|={E}=>m P) P (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  add_modal := mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_lwp

/-- Opening an accessor around an atomic expression: the goal at the inner mask is plain. -/
instance (priority := low) elimAcc_lwp_atomic {X : Type} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) :
    ElimAcc (Language.Atomic ↑s e) (fupd E₁ E₂) (fupd E₂ E₁) α β γ
      (lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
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
instance (priority := low) elimAcc_lwp_atomic_mupd {X : Type} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) :
    ElimAcc (Language.Atomic ↑s e) (mupd (Expr := Expr) (State := State) E₁ E₂)
      (mupd (Expr := Expr) (State := State) E₂ E₁) α β γ
      (lWP⟨r, g⟩ e @ s; i; E₁ {{ Φ }})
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

instance elimAcc_lwp_nonatomic {X : Type} (α β : X → IProp GF) (γ : X → Option (IProp GF)) :
    ElimAcc True (fupd E E) (fupd E E) α β γ (lWP⟨r, g⟩ e @ s; i; E {{ Φ }})
      (fun x => lWP⟨r, g⟩ e @ s; i; E {{ v, |={E}=> β x ∗ (γ x -∗? Φ v) }}) where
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

instance elimAcc_lwp_nonatomic_mupd {X : Type} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) :
    ElimAcc True (mupd (Expr := Expr) (State := State) E E)
      (mupd (Expr := Expr) (State := State) E E) α β γ (lWP⟨r, g⟩ e @ s; i; E {{ Φ }})
      (fun x => lWP⟨r, g⟩ e @ s; i; E {{ v, |={E}=>m β x ∗ (γ x -∗? Φ v) }}) where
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

/-- `iexact`/`iapply` of a plain `lWP` hypothesis in a goal with hypotheses. -/
instance fromAssumptionLwpPlain (p : Bool) :
    FromAssumption p .in (lWP e @ s; i; E {{ Φ }}) (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  from_assumption := intuitionisticallyIf_elim.trans lwp_plain

set_option synthInstance.checkSynthOrder false in
/-- `iapply` of a plain specification (a wand into `lWP`) in a goal with hypotheses. -/
instance (priority := low) intoWandLwpPlain (p q : Bool) (P P' : IProp GF)
    [h : FromAssumption q .out P P'] :
    IntoWand p q iprop(P' -∗ lWP e @ s; i; E {{ Φ }}) (.matching .result) P
      (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) where
  into_wand := (intuitionisticallyIf_mono <| wand_mono h.1 lwp_plain).trans
    intuitionisticallyIf_elim

end ProofMode

end Lwp

end Lantana
