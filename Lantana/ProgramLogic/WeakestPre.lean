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

public import Iris.BI.Lib.Fixpoint
public import Lantana.BaseLogic.LaterCredits
public import Lantana.ProgramLogic.Fairness
public import Lantana.ProgramLogic.OblForestRules
public import Lantana.ProgramLogic.Notation

/-! # The liveness weakest precondition `lWP`

`lWP e @ s; i; E {{ Φ }}`, the least fixpoint of `lwp.pre`, whose step is `lwp.step`, under the
declared fairness assumptions: its unfolding `lwp_unfold`, induction `lwp_ind_strong`, the
structural and derived rules, among them the custody of the state interpretation
`lwp_stateInterp_mupd` and its form with a second mask `lwp_stateInterp_mupd_gen`, the
later-credit rules and the proof-mode instances.  Structured
as Iris-Lean's `TotalWeakestPre`, with a thread id and the rounds of the obligation model in each
step; see `docs/program-logic.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)


/-- The ghost state of the program logic: the temporal layer, the state interpretation (which
receives the events so far), and the postcondition of forked threads. -/
class LantanaGS (Expr : Type) (State : Type) (Event Val : outParam Type) (GF : BundledGFunctors)
    [Language Expr State Event Val] [Crash Expr State Event Val]
    extends TemporalGS Expr State Event GF, StateInterp Expr State Event GF where
  /-- The postcondition of a forked thread. -/
  forkPost : ThreadId → Val → IProp GF

section Lwp

variable {Expr State Event Val Ectx : Type} {GF : BundledGFunctors}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [ModelGS Idx GF]
  [Fairness.Assumptions Idx Expr State]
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

theorem lwp.step_ne {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Expr} {n : SI}
    {ν₁ ν₂ : Expr → Nat → List Expr → IProp GF}
    (h : ∀ e₂ len efs, ν₁ e₂ len efs ≡{n}≡ ν₂ e₂ len efs) :
    lwp.step s i E e₁ ν₁ ≡{n}≡ lwp.step s i E e₁ ν₂ := by
  unfold lwp.step
  refine forall_ne fun _ => forall_ne fun _ => forall_ne fun _ => forall_ne fun _ =>
    forall_ne fun tp => imp_ne.ne .rfl <| imp_ne.ne .rfl <| wand_ne.ne .rfl <| fupd_ne.ne <|
    (mupdBase_ne _).ne <| sep_ne.ne .rfl <| forall_ne fun _ => forall_ne fun e₂ =>
    forall_ne fun _ => forall_ne fun efs => wand_ne.ne .rfl <| (mprog_ne _ _ _ _ _).ne <|
    (mphys_ne _ _ _ _ _ _).ne <| (mupdBase_ne _).ne <| fupd_ne.ne <|
    sep_ne.ne .rfl (h e₂ tp.length efs)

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

namespace lwp.Internal

-- Discrete OFEs on the argument types, as in `Iris.ProgramLogic.TotalWeakestPre`.
local instance (priority := low) : OFE CoPset := OFE.ofDiscrete _
local instance (priority := low) : OFE Expr := OFE.ofDiscrete _
local instance (priority := low) : OFE Val := OFE.ofDiscrete _
local instance (priority := low) : OFE ThreadId := OFE.ofDiscrete _

/-- The arguments of `lWP`, uncurried. -/
abbrev Args := ThreadId × CoPset × Expr × (Val → IProp GF)

/-- `lwp.pre` on the uncurried arguments. -/
abbrev pre' (s : Stuckness) (X : Args (Expr := Expr) (Val := Val) (GF := GF) → IProp GF) :
    Args (Expr := Expr) (Val := Val) (GF := GF) → IProp GF
  | (i, E, e, Φ) => lwp.pre s (fun i E e Φ => X (i, E, e, Φ)) i E e Φ

instance pre'_mono (s : Stuckness) :
    BIMonoPred (pre' (Expr := Expr) (Val := Val) (GF := GF) s) where
  mono_pred := by
    intro X Y _ _
    iintro #HXY %⟨i, E, e, Φ⟩ HX
    iapply lwp.pre_mono $$ [] HX
    iintro !> %i %E %e %Φ H
    iapply HXY $$ H
  mono_pred_ne {X} _ := ⟨fun {n} => fun ⟨i₁, E₁, e₁, Φ₁⟩ ⟨i₂, E₂, e₂, Φ₂⟩ ⟨hi, hE, he, hΦ⟩ => by
    obtain rfl := show i₁ = i₂ from hi
    obtain rfl := show E₁ = E₂ from hE
    obtain rfl := show e₁ = e₂ from he
    simp only [pre', lwp.pre]
    match toVal e₁ with
    | some v => exact (mupd_ne _ _).ne (hΦ v)
    | none =>
      refine lwp.step_ne fun e₂ _ _ => sep_ne.ne ?_ .rfl
      exact OFE.NonExpansive.ne (f := X) (x₁ := (i₁, E₁, e₂, Φ₁)) (x₂ := (i₁, E₁, e₂, Φ₂))
        ⟨.rfl, .rfl, .rfl, hΦ⟩⟩

/-- `lWP` as the least fixpoint. -/
def lfp (s : Stuckness) (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → IProp GF) : IProp GF :=
  bi_least_fixpoint (pre' s) (i, E, e, Φ)

theorem lfp_unfold {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
    {Φ : Val → IProp GF} : lfp s i E e Φ ⊣⊢ lwp.pre s (lfp s) i E e Φ :=
  equiv_iff.mp (least_fixpoint_unfold (pre' s))

omit [ModelGS Idx GF] in
/-- Rewriting along an internal equality, with the equality in a separating conjunction. -/
private theorem internalEq_rewrite_sep {A : Type _} [OFE A] {a b : A} (Ψ : A → IProp GF)
    [OFE.NonExpansive Ψ] : iprop(a ≡ b) ∗ Ψ a ⊢ Ψ b :=
  sep_and.trans (internalEq.rewrite' Ψ and_elim_l and_elim_r)

/-- Induction on the least fixpoint, for any `Ψ`, non-expansive or not. -/
theorem lfp_ind_strong (s : Stuckness)
    (Ψ : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) :
    □ (∀ i e E Φ, lwp.pre s (fun i E e Φ => iprop(Ψ i E e Φ ∧ lfp s i E e Φ)) i E e Φ -∗
        Ψ i E e Φ)
      ⊢ ∀ i e E Φ, lfp s i E e Φ -∗ Ψ i E e Φ := by
  let Ψ' : Args (Expr := Expr) (Val := Val) (GF := GF) → IProp GF :=
    fun x => iprop(∀ y : Args, x ≡ y → Ψ y.1 y.2.1 y.2.2.1 y.2.2.2)
  haveI hΨ' : OFE.NonExpansive Ψ' :=
    ⟨fun _ _ _ h => forall_ne fun y => imp_ne.ne ((internalEq.ne_l y).ne h) .rfl⟩
  letI : OFE.NonExpansive fun x => iprop(Ψ' x ∧ bi_least_fixpoint (pre' s) x) :=
    ⟨fun _ _ _ h => and_ne.ne (hΨ'.ne h) (OFE.NonExpansive.ne h)⟩
  unfold lfp
  iintro #IH %i %e %E %Φ H
  ihave H := least_fixpoint_ind (pre' s) Ψ' $$ [] %(i, E, e, Φ) H
  · iintro !> %x Hx %y Heq
    ihave Hy : pre' s (fun x => iprop(Ψ' x ∧ bi_least_fixpoint (pre' s) x)) y $$ [Hx Heq]
    · iapply internalEq_rewrite_sep (pre' s (fun x => iprop(Ψ' x ∧ bi_least_fixpoint (pre' s) x)))
      isplitl [Heq]
      · iexact Heq
      · iexact Hx
    obtain ⟨i, E, e, Φ⟩ := y
    iapply IH
    iapply lwp.pre_mono $$ [] Hy
    iintro !> %i %E %e %Φ H
    isplit
    · icases H with ⟨H, -⟩
      iapply H $$ %(i, E, e, Φ)
      ipureintro
      rfl
    · icases H with ⟨-, H⟩
      iexact H
  iapply H $$ %(i, E, e, Φ)
  ipureintro
  rfl

theorem lfp_ne {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} :
    OFE.NonExpansive (lfp (Expr := Expr) (GF := GF) s i E e) :=
  ⟨fun _ _ _ h => by
    refine OFE.NonExpansive.ne (f := bi_least_fixpoint (pre' s)) ?_
    exact ⟨.rfl, .rfl, .rfl, h⟩⟩

end lwp.Internal

instance instLwp : Lwp (IProp GF) Expr Val Stuckness ThreadId where
  lwp := lwp.Internal.lfp

/-! ## The defining equations and induction -/

theorem lwp_unfold {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → IProp GF} :
    lWP e @ s; i; E {{ Φ }} ⊣⊢ lwp.pre s (Lwp.lwp (PROP := IProp GF) s) i E e Φ :=
  lwp.Internal.lfp_unfold

/-- Induction on `lWP`, with the fixpoint available in the hypothesis. -/
theorem lwp_ind_strong (s : Stuckness)
    (Ψ : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) :
    □ (∀ i e E Φ,
        lwp.pre s (fun i E e Φ => iprop(Ψ i E e Φ ∧ lWP e @ s; i; E {{ Φ }})) i E e Φ -∗ Ψ i E e Φ)
      ⊢ ∀ i e E Φ, lWP e @ s; i; E {{ Φ }} -∗ Ψ i E e Φ :=
  lwp.Internal.lfp_ind_strong s Ψ

/-- Induction on `lWP`. -/
theorem lwp_ind (s : Stuckness) (Ψ : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) :
    □ (∀ i e E Φ, lwp.pre s Ψ i E e Φ -∗ Ψ i E e Φ)
      ⊢ ∀ i e E Φ, lWP e @ s; i; E {{ Φ }} -∗ Ψ i E e Φ := by
  iintro #IH
  iapply lwp_ind_strong s Ψ
  iintro !> %i %e %E %Φ H
  iapply IH
  iapply lwp.pre_mono $$ [] H
  iintro !> %i %E %e %Φ H
  icases H with ⟨H, -⟩
  iexact H

instance lwp_ne {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} :
    OFE.NonExpansive (Lwp.lwp (PROP := IProp GF) (Val := Val) s i E e) :=
  lwp.Internal.lfp_ne

/-! ## Structural rules -/

section Rules
variable {s s₁ s₂ : Stuckness} {i : ThreadId} {E E₁ E₂ : CoPset} {e : Expr}
  {Φ Ψ : Val → IProp GF} {P : IProp GF}

theorem fupd_lwp : (|={E}=> lWP e @ s; i; E {{ Φ }}) ⊢ lWP e @ s; i; E {{ Φ }} := by
  simp only [(lwp_unfold (e := e)).to_eq, lwp.pre]
  iintro H
  cases toVal e with
  | some v =>
    imod H
    iexact H
  | none =>
    unfold lwp.step
    iintro %K %h %n %σ₁ %tp %hK %hi Hσ
    imod H
    iapply H $$ %K %h %n %σ₁ %tp %hK %hi Hσ

theorem mupd_lwp : (|={E}=>m lWP e @ s; i; E {{ Φ }}) ⊢ lWP e @ s; i; E {{ Φ }} := by
  simp only [(lwp_unfold (e := e)).to_eq, lwp.pre]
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

/-- Custody of the state interpretation, with a second mask: before a step of thread `i`, a base
model update at the current position is handed the state interpretation, at the current state,
events so far and pool, in which `i` runs `e`, and returns it at the mask `E'` with the weakest
precondition under a model update from `E'` back to `E`. -/
theorem lwp_stateInterp_mupd_gen {E' : CoPset} (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E'}=>
        stateInterp σ es tp ∗ |={E',E}=>m lWP e @ s; i; E {{ Φ }}) ⊢
      lWP e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_unfold.2
  simp only [lwp.pre, he]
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
  ihave Hwp := lwp_unfold.1 $$ Hwp
  simp only [lwp.pre, he]
  unfold lwp.step
  iapply Hwp $$ %K %h %n %σ₁ %tp %hK %hi Hσ

/-- Custody of the state interpretation: before a step of thread `i`, a base model update at the
current position is handed the state interpretation, at the current state, events so far and
pool, in which `i` runs `e`, and returns it with the weakest precondition. -/
theorem lwp_stateInterp_mupd (he : toVal e = none) :
    (∀ (K : Ectx) (n : Nat) (σ : State) (es : List Event) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e)⌝ →
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E}=>
        stateInterp σ es tp ∗ lWP e @ s; i; E {{ Φ }}) ⊢
      lWP e @ s; i; E {{ Φ }} := by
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
    lWP e @ s₁; i; E₁ {{ Φ }} ⊢ (∀ v, Φ v ={E₂}=∗m Ψ v) -∗ lWP e @ s₂; i; E₂ {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_ind_strong s₁ (fun i E₁ e Φ => iprop(∀ E₂ Ψ, ⌜E₁ ⊆ E₂⌝ -∗
      (∀ v, Φ v ={E₂}=∗m Ψ v) -∗ lWP e @ s₂; i; E₂ {{ Ψ }})) $$ [] %i %e %E₁ %Φ H %E₂ %Ψ %hE HΦ
  iintro !> %i %e %E₁ %Φ IH %E₂ %Ψ %hE HΦ
  rw [lwp_unfold.to_eq]
  unfold lwp.pre
  cases toVal e with
  | some v =>
    imod mupd_mask_mono hE $$ IH with HΦv
    iapply HΦ $$ HΦv
  | none =>
    unfold lwp.step
    iintro %K %h %n %σ₁ %tp %hK %hi Hσ
    imod fupd_mask_subseteq hE with Hclose
    imod IH $$ %K %h %n %σ₁ %tp %hK %hi Hσ with IH
    imodintro
    imod IH with ⟨%hred, IH⟩
    imodintro
    isplitr
    · ipureintro
      exact Stuckness.maybeReducible_mono hs hred
    iintro %es %e₂ %σ₂ %efs %hstep
    ispecialize IH $$ %es %e₂ %σ₂ %efs %hstep
    iapply mprog_wand $$ [Hclose HΦ] IH
    iintro IH
    iapply mphys_wand $$ [Hclose HΦ] IH
    iintro IH
    iapply mupdBase_wand $$ [Hclose HΦ] IH
    iintro IH
    imod IH with ⟨Hσ, ⟨IH, -⟩, Hefs⟩
    imod Hclose
    imodintro
    iframe Hσ
    isplitl [IH HΦ]
    · iapply IH $$ %E₂ %Ψ %hE HΦ
    · iapply BigSepL.bigSepL_impl $$ Hefs
      iintro !> %j %ef %_ ⟨Hef, -⟩
      iapply Hef $$ %⊤ %_ %(Std.LawfulSet.subset_refl)
      iintro %v Hv
      iapply mupd_intro $$ Hv

theorem lwp_strong_mono (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    lWP e @ s₁; i; E₁ {{ Φ }} ⊢ (∀ v, Φ v ={E₂}=∗ Ψ v) -∗ lWP e @ s₂; i; E₂ {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_strong_mono_mupd hs hE $$ H
  iintro %v Hv
  iapply fupd_mupd
  iapply HΦ $$ Hv

theorem lwp_mupd : lWP e @ s; i; E {{ v, |={E}=>m Φ v }} ⊢ lWP e @ s; i; E {{ Φ }} := by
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

theorem lwp_value' {v : Val} : Φ v ⊢ lWP (v : Expr) @ s; i; E {{ Φ }} :=
  mupd_intro.trans lwp_value_mupd'.mpr

theorem lwp_value {v : Val} [Language.IntoVal e v] : Φ v ⊢ lWP e @ s; i; E {{ Φ }} :=
  mupd_intro.trans lwp_value_mupd.mpr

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

theorem lwp_atomic_mupd [hatom : Language.Atomic ↑s e] :
    (|={E₁,E₂}=>m lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }}) ⊢ lWP e @ s; i; E₁ {{ Φ }} := by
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
    lWP e @ s; i; E {{ v, lWP (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_ind_strong s (fun i E e Ψ => iprop(∀ Φ,
      (∀ v, Ψ v -∗ lWP (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) -∗
        lWP (fill K e) @ s; i; E {{ Φ }}))
    $$ [] %i %e %E %_ H %Φ []
  · iintro !> %i %e %E %Ψ IH %Φ HΦ
    unfold lwp.pre
    cases he : toVal e with
    | some v =>
      obtain rfl := Iris.ProgramLogic.ToVal.coe_of_toVal_eq_some he
      iapply mupd_lwp
      imod IH
      imodintro
      iapply HΦ $$ IH
    | none =>
      rw [(lwp_unfold (e := fill K e)).to_eq]
      simp only [lwp.pre, hK.toVal_eq_none_fill he]
      unfold lwp.step
      iintro %K₁ %h %n %σ₁ %tp %hK₁ %hi Hσ
      rw [EvContext.fill_comp] at hi
      imod IH $$ %(EvContextOps.comp K₁ K) %h %n %σ₁ %tp %(Language.Context.fillComp K₁ K) %hi Hσ
        with IH
      isimp only [← EvContext.fill_comp] at IH
      imodintro
      imod IH with ⟨%hred, IH⟩
      imodintro
      isplitr
      · ipureintro
        cases s
        · exact Language.Context.reducible_fill (fill K) hred
        · trivial
      iintro %es %e₂ %σ₂ %efs %hstep
      obtain ⟨e₂', rfl, hstep'⟩ := hK.primStep_fill_inv he hstep
      ispecialize IH $$ %es %e₂' %σ₂ %efs %hstep'
      iapply mprog_wand $$ [HΦ] IH
      iintro IH
      iapply mphys_wand $$ [HΦ] IH
      iintro IH
      iapply mupdBase_wand $$ [HΦ] IH
      iintro IH
      imod IH with ⟨Hσ, ⟨IH, -⟩, Hefs⟩
      imodintro
      iframe Hσ
      isplitl [IH HΦ]
      · iapply IH $$ %Φ HΦ
      · iapply BigSepL.bigSepL_mono_of_forall and_elim_r $$ Hefs
  · iintro %v Hv
    iexact Hv

theorem lwp_bind_step (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    lWP e @ s; i; E {{ v, |={E}=>m lWP (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }} ⊢
      lWP (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_bind K
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply mupd_lwp $$ Hv

theorem lwp_bind_mupd (K : Ectx) [Language.Context (fill (Expr := Expr) K)] :
    (|={E}=>m lWP e @ s; i; E {{ v, |={E}=>m lWP (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }} }}) ⊢
      |={E}=>m lWP (fill K e) @ s; i; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply lwp_bind_step K $$ H

theorem mupd_lwp_mupd :
    (|={E}=>m lWP e @ s; i; E {{ v, |={E}=>m Φ v }}) ⊢ |={E}=>m lWP e @ s; i; E {{ Φ }} := by
  iintro H
  imod H
  imodintro
  iapply lwp_mupd $$ H

/-! ## Derived rules -/

theorem lwp_fupd : lWP e @ s; i; E {{ v, |={E}=> Φ v }} ⊢ lWP e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_atomic [Language.Atomic ↑s e] :
    (|={E₁,E₂}=> lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=> Φ v }}) ⊢ lWP e @ s; i; E₁ {{ Φ }} := by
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
    (|={E₁,E₂}=>m |={E₂,E₁}=>m P) ∗ lWP e @ s; i; E₂ {{ v, P -∗ |={E₁}=>m Φ v }} ⊢
      lWP e @ s; i; E₁ {{ Φ }} := by
  iintro ⟨HP, H⟩
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwp_step_fupd (_ : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> P) ∗ lWP e @ s; i; E₂ {{ v, P ={E₁}=∗ Φ v }} ⊢
      lWP e @ s; i; E₁ {{ Φ }} := by
  iintro ⟨HP, H⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v H
  imod HP
  imod HP
  iapply H $$ HP

theorem lwp_mono (h : ∀ v, Φ v ⊢ Ψ v) : lWP e @ s; i; E {{ Φ }} ⊢ lWP e @ s; i; E {{ Ψ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply h $$ Hv

theorem lwp_stuck_mono (hs : s₁ ≤ s₂) : lWP e @ s₁; i; E {{ Φ }} ⊢ lWP e @ s₂; i; E {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono hs Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_stuck_weaken : lWP e @ s; i; E {{ Φ }} ⊢ lWP e @ i; E ?{{ Φ }} :=
  lwp_stuck_mono (by cases s <;> simp [LE.le])

theorem lwp_mask_mono (hE : E₁ ⊆ E₂) : lWP e @ s; i; E₁ {{ Φ }} ⊢ lWP e @ s; i; E₂ {{ Φ }} := by
  iintro H
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) hE $$ H
  iintro %v Hv
  iexact Hv

theorem lwp_frame_left {R : IProp GF} :
    R ∗ lWP e @ s; i; E {{ Φ }} ⊢ lWP e @ s; i; E {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwp_frame_right {R : IProp GF} :
    lWP e @ s; i; E {{ Φ }} ∗ R ⊢ lWP e @ s; i; E {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iframe

theorem lwp_frame_step_left {R : IProp GF} (he : toVal e = none) (hE : E₂ ⊆ E₁) :
    (|={E₁,E₂}=> |={E₂,E₁}=> R) ∗ lWP e @ s; i; E₂ {{ Φ }} ⊢
      lWP e @ s; i; E₁ {{ v, R ∗ Φ v }} := by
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
    lWP e @ s; i; E₂ {{ Φ }} ∗ (|={E₁,E₂}=> |={E₂,E₁}=> R) ⊢
      lWP e @ s; i; E₁ {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_mono (fun _ => sep_comm.mp)
  iapply lwp_frame_step_left he hE
  iframe

theorem lwp_frame_step_left' {R : IProp GF} (he : toVal e = none) :
    R ∗ lWP e @ s; i; E {{ Φ }} ⊢ lWP e @ s; i; E {{ v, R ∗ Φ v }} := by
  iintro ⟨HR, H⟩
  iapply lwp_frame_step_left he Std.LawfulSet.subset_refl
  iframe

theorem lwp_frame_step_right' {R : IProp GF} (he : toVal e = none) :
    lWP e @ s; i; E {{ Φ }} ∗ R ⊢ lWP e @ s; i; E {{ v, Φ v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply lwp_frame_step_right he Std.LawfulSet.subset_refl
  iframe

theorem lwp_wand : lWP e @ s; i; E {{ Φ }} ⊢ (∀ v, Φ v -∗ Ψ v) -∗ lWP e @ s; i; E {{ Ψ }} := by
  iintro H HΦ
  iapply lwp_strong_mono (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  imodintro
  iapply HΦ $$ Hv

theorem lwp_wand_left : (∀ v, Φ v -∗ Ψ v) ∗ lWP e @ s; i; E {{ Φ }} ⊢ lWP e @ s; i; E {{ Ψ }} := by
  iintro ⟨HΦ, H⟩
  iapply lwp_wand $$ H HΦ

theorem lwp_wand_right : lWP e @ s; i; E {{ Φ }} ∗ (∀ v, Φ v -∗ Ψ v) ⊢ lWP e @ s; i; E {{ Ψ }} := by
  iintro ⟨H, HΦ⟩
  iapply lwp_wand $$ H HΦ

theorem lwp_frame_wand {R : IProp GF} :
    R ⊢ lWP e @ s; i; E {{ v, R -∗ Φ v }} -∗ lWP e @ s; i; E {{ Φ }} := by
  iintro HR H
  iapply lwp_wand $$ H
  iintro %v HΦ
  iapply HΦ $$ HR

/-! ## Later credits -/

/-- Spending one transfinite later credit strips a later in front of `lWP`. -/
theorem lwp_credit_later : £ₒ 1 ⊢ ▷ lWP e @ s; i; E {{ Φ }} -∗ lWP e @ s; i; E {{ Φ }} := by
  iintro Hc H
  iapply fupd_lwp
  iapply lc_fupd_elim_later_ord $$ Hc H

theorem lwp_credit_later_nat : £ₙ 1 ⊢ ▷ lWP e @ s; i; E {{ Φ }} -∗ lWP e @ s; i; E {{ Φ }} :=
  lwp_credit_later

theorem lwp_credit_laterN (n : Nat) :
    £ₙ n ⊢ ▷^[n] lWP e @ s; i; E {{ Φ }} -∗ lWP e @ s; i; E {{ Φ }} := by
  iintro Hc H
  iapply fupd_lwp
  iapply lc_fupd_add_laterN n $$ Hc
  iapply laterN_mono n fupd_intro $$ H

end Rules

/-! ## Proof-mode instances -/

section ProofMode

variable {s : Stuckness} {i : ThreadId} {E E₁ E₂ : CoPset} {e : Expr}
  {Φ Ψ : Val → IProp GF} {P R : IProp GF}

instance frameLwp {p : Bool} [H : ∀ v, FrameInstantiateExistDisabled p R (Φ v) (Ψ v)] :
    Frame p R (lWP e @ s; i; E {{ Φ }}) (lWP e @ s; i; E {{ Ψ }}) where
  frame := lwp_frame_left.trans (lwp_mono fun v => (H v).frame_instantiatiate_exist_disabled.frame)

instance isExcept0Lwp : IsExcept0 (lWP e @ s; i; E {{ Φ }}) where
  is_except0 := (except0_mono fupd_intro).trans (BIFUpdate.except0.trans fupd_lwp)

instance (priority := default + 10) elimModalFupdLwp {p io} :
    ElimModal True p io false iprop(|={E}=> P) P (lWP e @ s; i; E {{ Φ }})
      (lWP e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans (fupd_wand_right.trans fupd_lwp)

instance elimModalBupdLwp {p io} :
    ElimModal True p io false iprop(|==> P) P (lWP e @ s; i; E {{ Φ }})
      (lWP e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left (intuitionisticallyIf_mono
    (BIUpdateFUpdate.fupd_of_bupd (E := E)))).trans
      ((elimModalFupdLwp (p := p) (io := io)).elim_modal trivial)

instance (priority := default + 10) elimModalMupdLwp {p io} :
    ElimModal True p io false (|={E}=>m P) P (lWP e @ s; i; E {{ Φ }})
      (lWP e @ s; i; E {{ Φ }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_lwp

/-- The error message for a non-mask-changing update at a mask other than the goal's. -/
instance (priority := low) elimModalFupdLwp_wrongMask {p io} :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
Use `iapply fupd_lwp; imod (fupd_mask_subseteq E₂)` to adjust the mask of your goal to `E₂`")
      p io false iprop(|={E₂}=> P) iprop(False) (lWP e @ s; i; E₁ {{ Φ }}) iprop(False) where
  elim_modal := nofun

instance elimModalFupdLwpAtomic {p io} :
    ElimModal (Language.Atomic ↑s e) p io false iprop(|={E₁,E₂}=> P) P
      (lWP e @ s; i; E₁ {{ Φ }}) (lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=> Φ v }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans
    (fupd_wand_right.trans lwp_atomic)

instance elimModalMupdLwpAtomic {p io} :
    ElimModal (Language.Atomic ↑s e) p io false (|={E₁,E₂}=>m P) P
      (lWP e @ s; i; E₁ {{ Φ }}) (lWP e @ s; i; E₂ {{ v, |={E₂,E₁}=>m Φ v }}) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <|
    mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans lwp_atomic_mupd

/-- Error message for a mask-changing update in front of a non-atomic expression. -/
instance (priority := low) elimModalFupdLwpAtomic_wrongMask {E₂' : CoPset} {p io} :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
Use `imod (fupd_mask_subseteq E₂)` to adjust the mask of your goal to `E₂`")
      p io false iprop(|={E₂,E₂'}=> P) iprop(False) (lWP e @ s; i; E₁ {{ Φ }}) iprop(False) where
  elim_modal := nofun

instance addModalFupdLwp : AddModal iprop(|={E}=> P) P (lWP e @ s; i; E {{ Φ }}) where
  add_modal := fupd_wand_right.trans fupd_lwp

instance addModalMupdLwp : AddModal (|={E}=>m P) P (lWP e @ s; i; E {{ Φ }}) where
  add_modal := mupd_frame_right.trans <| (mupd_mono wand_elim_right).trans mupd_lwp

instance (priority := low) elimAcc_lwp_atomic {X : Type} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) :
    ElimAcc (Language.Atomic ↑s e) (fupd E₁ E₂) (fupd E₂ E₁) α β γ
      (lWP e @ s; i; E₁ {{ Φ }})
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

instance (priority := low) elimAcc_lwp_atomic_mupd {X : Type} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) :
    ElimAcc (Language.Atomic ↑s e) (mupd (Expr := Expr) (State := State) E₁ E₂)
      (mupd (Expr := Expr) (State := State) E₂ E₁) α β γ
      (lWP e @ s; i; E₁ {{ Φ }})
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
    ElimAcc True (fupd E E) (fupd E E) α β γ (lWP e @ s; i; E {{ Φ }})
      (fun x => lWP e @ s; i; E {{ v, |={E}=> β x ∗ (γ x -∗? Φ v) }}) where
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
      (mupd (Expr := Expr) (State := State) E E) α β γ (lWP e @ s; i; E {{ Φ }})
      (fun x => lWP e @ s; i; E {{ v, |={E}=>m β x ∗ (γ x -∗? Φ v) }}) where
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

end ProofMode

end Lwp

end Lantana
