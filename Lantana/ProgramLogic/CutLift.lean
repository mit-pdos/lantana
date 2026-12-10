/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Cut

/-! # Lifting the weakest precondition over a cut

`lwp_lift_cut`: a judgment over the cut at `b` (`lwpCut`) is `lWP` over every domain that
contains the cut, at every temporal layer; `lwp_lift_cut_wand` runs it with a receiver's
postcondition and `lwpCut_lift_cut` moves it to a larger cut. A step is lifted as one bracket
of masks (`fupd_lift_cut_bracket`), as is the model update (`mupdFancy_lift_cut`), with the
temporal layer of the domain opened to the layer of the cut and a frame before and closed after
(`lwp_lift_cut_layer`, `lwp_step_lift_cut_layer`, `mupd_lift_cut_layer`); for `lwpCut` the
frame is the whole layer.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)

section MUpd

variable {Expr State Event : Type} {GF : WorldSig} {Idx : Type} [InvGS GF] [D : InvDomain GF]
  [ModelGS Idx GF] [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF]
  [TemporalInterp Expr State Event GF] {b : GF.I}
  (hb : NSet.Subset (NoStepIndex.cut b) D.dom)
include hb

/-- The fancy model update over the cut lifts to the domain if its final mask is in its first. -/
theorem mupdFancy_lift_cut {E₁ E₂ : CoPset} (hE : E₂ ⊆ E₁) (n : Nat) (P : IProp GF) :
    (letI := InvDomain.cut b; mupdFancy E₁ E₂ n P) ⊢ mupdFancy E₁ E₂ n P := by
  unfold mupdFancy
  exact fupd_lift_cut_bracket hb hE (A := Unit)
    (fun Q => letI := InvDomain.cut b; mupdBase n (Q ())) (fun Q => mupdBase n (Q ()))
    (fun Q => mupdBase_lift_cut hb n (Q ())) (fun _ _ => (forall_elim ()).trans mupdBase_wand)
    (Φ := fun _ => P)

/-- The model update over the cut at the temporal layer `Tc` is the model update over the domain,
if its final mask is in its first and the layer of the domain opens to `Tc` and a frame `F` by a
basic update and closes back from them. -/
theorem mupd_lift_cut_layer (Tc F : IProp GF)
    (hopen : temporalInterp Expr State Event ⊢ |==> (Tc ∗ F))
    (hclose : Tc ∗ F ⊢ temporalInterp Expr State Event) {E₁ E₂ : CoPset} (hE : E₂ ⊆ E₁)
    (P : IProp GF) :
    (letI := InvDomain.cut b; letI : TemporalInterp Expr State Event GF := ⟨Tc⟩
     iprop(|={E₁,E₂}=>m P)) ⊢ |={E₁,E₂}=>m P := by
  have hupd : ∀ n (Q : IProp GF), iprop(|==> mupdFancy E₁ E₂ n Q) ⊢ mupdFancy E₁ E₂ n Q :=
    fun _ _ => by
      unfold mupdFancy
      iintro H
      imod H
      iexact H
  unfold mupd historyTInterp
  iintro H %h %n %σ %tp ⟨Hh, HT⟩
  iapply hupd
  imod hopen $$ HT with ⟨HT, HF⟩
  imodintro
  ihave H := H $$ %h %n %σ %tp [Hh HT]
  · iframe Hh HT
  ihave H := mupdFancy_lift_cut hb hE n _ $$ H
  unfold mupdFancy
  imod H
  imodintro
  iapply mupdBase_wand $$ [HF] H
  iintro H
  imod H with ⟨⟨Hh, HT⟩, HP⟩
  imodintro
  iframe Hh HP
  iapply hclose
  iframe HT HF

/-- The model update over the cut, with the temporal layer that holds nothing, is the model
update over the domain at every temporal layer, if its final mask is in its first. -/
theorem mupd_lift_cut_temporal {E₁ E₂ : CoPset} (hE : E₂ ⊆ E₁) (P : IProp GF) :
    (letI := InvDomain.cut b
     letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
     iprop(|={E₁,E₂}=>m P)) ⊢ |={E₁,E₂}=>m P :=
  mupd_lift_cut_layer hb iprop(emp) (temporalInterp Expr State Event)
    (emp_sep.2.trans bupd_intro) emp_sep.1 hE P

end MUpd

section Lwp

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [InvGS GF]
  [D : InvDomain GF] [ModelGS Idx GF] [Fairness.Assumptions Idx Expr State]
  [Crash Expr State Event Val]
  [L : LantanaGS Expr State Event Val GF] [TI : TemporalInterp Expr State Event GF] {b : GF.I}

/-- The part of a step of `lWP` between the opening and the closing of the masks; `Q` closes them
after the events, expression, state and forked threads of the step. -/
def lwp.stepMid (s : Stuckness) (i : ThreadId) (K : Ectx) (n : Nat) (σ₁ : State)
    (tp : ThreadPool Expr) (e₁ : Expr) (Q : List Event × Expr × State × List Expr → IProp GF) :
    IProp GF :=
  iprop(|=[n]=>m
    ⌜s.MaybeReducible (e₁, σ₁)⌝ ∗
    ∀ (es : List Event) (e₂ : Expr) (σ₂ : State) (efs : List Expr),
      ⌜primStep (e₁, σ₁) es (e₂, σ₂, efs)⌝ -∗
      mprog n tp.length (Cfg.Crashed (tp, σ₁))
        (Fairness.Assumptions.move (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂)) i
        (mphys n (n + 1) tp.length (tp.length + efs.length)
          (Cfg.Crashed (tp, σ₁)) (Cfg.Crashed (tp.set i (fill K e₂) ++ efs, σ₂))
          (|=[n + 1]=>m Q (es, e₂, σ₂, efs))))

/-- `lwp.step` with its middle part named. -/
theorem lwp.step_eq_stepMid {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Expr}
    {ν : Expr → Nat → List Expr → IProp GF} :
    lwp.step s i E e₁ ν = iprop(∀ (K : Ectx) (h : List (HistEntry Expr State Event)) (n : Nat)
      (σ₁ : State) (tp : ThreadPool Expr),
      ⌜Language.Context (fill (Expr := Expr) K)⌝ → ⌜tp[i]? = some (fill K e₁)⌝ →
      historyTInterp h n σ₁ tp ={E,∅}=∗
      lwp.stepMid s i K n σ₁ tp e₁ fun a => iprop(|={∅,E}=>
        historyTInterp (h ++ [(a.2.2.1, tp.set i (fill K a.2.1) ++ a.2.2.2, a.1)]) (n + 1)
          a.2.2.1 (tp.set i (fill K a.2.1) ++ a.2.2.2) ∗
        ν a.2.1 tp.length a.2.2.2)) :=
  rfl

omit L TI in
theorem lwp.stepMid_wand {s : Stuckness} {i : ThreadId} {K : Ectx} {n : Nat} {σ₁ : State}
    {tp : ThreadPool Expr} {e₁ : Expr} {Q Q' : List Event × Expr × State × List Expr → IProp GF} :
    (∀ a, Q a -∗ Q' a) ⊢ lwp.stepMid s i K n σ₁ tp e₁ Q -∗ lwp.stepMid s i K n σ₁ tp e₁ Q' := by
  unfold lwp.stepMid
  iintro HQ H
  iapply mupdBase_wand $$ [HQ] H
  iintro ⟨%hred, H⟩
  isplitr
  · ipureintro
    exact hred
  iintro %es %e₂ %σ₂ %efs %hstep
  ispecialize H $$ %es %e₂ %σ₂ %efs %hstep
  iapply mprog_wand $$ [HQ] H
  iintro H
  iapply mphys_wand $$ [HQ] H
  iintro H
  iapply mupdBase_wand $$ [HQ] H
  iapply HQ

section Lift

variable (hb : NSet.Subset (NoStepIndex.cut b) D.dom)
include hb

omit L TI in
theorem lwp.stepMid_lift_cut {s : Stuckness} {i : ThreadId} {K : Ectx} {n : Nat} {σ₁ : State}
    {tp : ThreadPool Expr} {e₁ : Expr} {Q : List Event × Expr × State × List Expr → IProp GF} :
    (letI := InvDomain.cut b; lwp.stepMid s i K n σ₁ tp e₁ Q) ⊢
      lwp.stepMid s i K n σ₁ tp e₁ Q := by
  unfold lwp.stepMid
  refine (mupdBase_lift_cut hb n _).trans <| mupdBase_mono <| sep_mono_right <|
    forall_mono fun es => forall_mono fun e₂ => forall_mono fun σ₂ => forall_mono fun efs =>
    wand_mono_right <| (mprog_lift_cut hb _ _ _ _ _ _).trans <|
    wand_entails <| (entails_wand ?_).trans (mprog_wand _ _ _ _ _ _ _)
  exact (mphys_lift_cut hb _ _ _ _ _ _ _).trans <| wand_entails <|
    (entails_wand (mupdBase_lift_cut hb _ _)).trans (mphys_wand _ _ _ _ _ _ _ _)

/-- A step over the cut at the temporal layer `Tc` is a step over the domain, if the layer of the
domain opens to `Tc` and a frame `F` by a basic update and closes back from them. -/
theorem lwp_step_lift_cut_layer (Tc F : IProp GF)
    (hopen : temporalInterp Expr State Event ⊢ |==> (Tc ∗ F))
    (hclose : Tc ∗ F ⊢ temporalInterp Expr State Event) {s : Stuckness} {i : ThreadId}
    {E : CoPset} {e₁ : Expr} (ν : Expr → Nat → List Expr → IProp GF) :
    (letI := InvDomain.cut b; letI : TemporalInterp Expr State Event GF := ⟨Tc⟩
     lwp.step s i E e₁ ν) ⊢ lwp.step s i E e₁ ν := by
  rw [lwp.step_eq_stepMid (D := InvDomain.cut b) (TI := ⟨Tc⟩), lwp.step_eq_stepMid]
  unfold historyTInterp
  iintro H %K %h %n %σ₁ %tp %hK %hi ⟨Hh, HT⟩
  imod hopen $$ HT with ⟨HT, HF⟩
  ihave H := H $$ %K %h %n %σ₁ %tp %hK %hi [Hh HT]
  · iframe Hh HT
  ihave H := fupd_lift_cut_bracket hb Std.LawfulSet.subset_refl
    (letI := InvDomain.cut b; lwp.stepMid s i K n σ₁ tp e₁) (lwp.stepMid s i K n σ₁ tp e₁)
    (fun _ => lwp.stepMid_lift_cut hb) (fun _ _ => lwp.stepMid_wand) $$ H
  imod H
  imodintro
  iapply lwp.stepMid_wand $$ [HF] H
  iintro %a H
  imod H with ⟨⟨Hh, HT⟩, Hν⟩
  imodintro
  iframe Hh Hν
  iapply hclose
  iframe HT HF

/-- A step over the cut, with the temporal layer that holds nothing, is a step over the domain
at every temporal layer. -/
theorem lwp_step_lift_cut {s : Stuckness} {i : ThreadId} {E : CoPset} {e₁ : Expr}
    (ν : Expr → Nat → List Expr → IProp GF) :
    (letI := InvDomain.cut b
     letI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF)
     lwp.step s i E e₁ ν) ⊢ lwp.step s i E e₁ ν :=
  lwp_step_lift_cut_layer hb iprop(emp) (temporalInterp Expr State Event)
    (emp_sep.2.trans bupd_intro) emp_sep.1 ν

/-- `lWP` over the cut at the temporal layer `Tc` is `lWP` over the domain, if the layer of the
domain opens to `Tc` and a frame `F` by a basic update and closes back from them. -/
theorem lwp_lift_cut_layer (Tc F : IProp GF)
    (hopen : temporalInterp Expr State Event ⊢ |==> (Tc ∗ F))
    (hclose : Tc ∗ F ⊢ temporalInterp Expr State Event) {s : Stuckness} {i : ThreadId}
    {E : CoPset} {e : Expr} {Φ : Val → IProp GF} :
    (letI := InvDomain.cut b; letI : TemporalInterp Expr State Event GF := ⟨Tc⟩
     lWP e @ s; i; E {{ Φ }}) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine lwp_coind_plain (i := i) (E := E) (e := e) (Φ := Φ) (fun i E e Φ =>
    letI := InvDomain.cut b; letI : TemporalInterp Expr State Event GF := ⟨Tc⟩
    lWP e @ s; i; E {{ Φ }}) (fun i E e Φ => ?_)
  refine (letI := InvDomain.cut b; letI : TemporalInterp Expr State Event GF := ⟨Tc⟩
    lwp_unfold (s := s) (i := i) (E := E) (e := e) (Φ := Φ)).1.trans ?_
  cases he : toVal e with
  | some v =>
    simp only [lwp.pre, he]
    exact mupd_lift_cut_layer hb Tc F hopen hclose Std.LawfulSet.subset_refl _
  | none =>
    simp only [lwp.pre, he]
    refine (lwp_step_lift_cut_layer hb Tc F hopen hclose _).trans <| wand_entails <|
      Entails.trans ?_ lwp.step_mono
    iintro - %e₂ %len %efs ⟨H, Hefs⟩
    isplitl [H]
    · ileft
      iexact H
    · iapply BigSepL.bigSepL_impl $$ Hefs
      iintro !> %j %ef %_ Hef
      ileft
      iexact Hef

/-- A judgment over the cut is `lWP` over every domain that contains the cut, at every temporal
layer. -/
theorem lwp_lift_cut {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
    {Φ : Val → IProp GF} : lwpCut b s i E e Φ ⊢ lWP e @ s; i; E {{ Φ }} :=
  lwp_lift_cut_layer hb iprop(emp) (temporalInterp Expr State Event)
    (emp_sep.2.trans bupd_intro) emp_sep.1

/-- A judgment over the cut run with the postcondition of its receiver, at any coinduction
hypotheses. -/
theorem lwp_lift_cut_wand {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
    {Q Φ : Val → IProp GF} {r g : lwp.Hyp Expr Val GF} :
    lwpCut b s i E e Q ⊢ (∀ v, Q v -∗ Φ v) -∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} :=
  (lwp_lift_cut hb).trans <| lwp_plain.trans lwp_wand

end Lift

theorem lwp_lift_cut_full [FullDomain GF] {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr}
    {Φ : Val → IProp GF} : lwpCut b s i E e Φ ⊢ lWP e @ s; i; E {{ Φ }} :=
  lwp_lift_cut (FullDomain.cut_subset_dom b)

omit D TI in
/-- A judgment over the cut at `c` is one over every larger cut. -/
theorem lwpCut_lift_cut {c : GF.I} (hcb : c ≤ b) {s : Stuckness} {i : ThreadId} {E : CoPset}
    {e : Expr} {Φ : Val → IProp GF} : lwpCut c s i E e Φ ⊢ lwpCut b s i E e Φ :=
  lwp_lift_cut (D := InvDomain.cut b)
    (TI := TemporalInterp.empty (Expr := Expr) (State := State) (Event := Event) (GF := GF))
    (NoStepIndex.cut_mono hcb)

end Lwp

end Lantana
