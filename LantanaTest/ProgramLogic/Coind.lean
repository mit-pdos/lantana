/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Coind
public import Lantana.ProgramLogic.EctxLifting
public import Lantana.ProgramLogic.OwnedActions
public import Lantana.ProgramLogic.Ranks
public import Lantana.BaseLogic.Invariants
public import Lantana.BaseLogic.Ranks

/-! Tests for `lWP` with coinduction hypotheses, over an arbitrary language: a plain goal stays
plain through the rules and the lifting lemmas (checked by `guard_lwp` and `guard_lwp_plain`,
which compare the hypotheses of the judgments syntactically); a loop by `lwp_coind`,
`lwp_step_intro` and `lwp_base`; a plain specification applied inside the loop; an invariant
opened around an atomic expression inside the loop; a loop whose step is a lifting lemma; loops
by `lwp_cofix` and `lwp_cofix_indexed`; loops by the tactic `lwp_coind` (one, none and a
generalized postcondition, nested loops, its error). -/

namespace LantanaTest.ProgramLogic.Coind

open Iris Iris.BI Iris.ProofMode Lantana
open NoStepIndex (HasRank)
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
variable {Idx : Type} [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
  [TemporalInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ Ψ : Val → IProp GF}

/-! ## A plain goal stays plain -/

open Lean in
/-- The arguments at the positions `idx` of the applications of `Lwp.lwp` in `e`, in order,
`none` for an application of the constant `c`. -/
meta partial def lwpArgs (idx : List Nat) (c : Name) (e : Lean.Expr)
    (acc : Array (Option Lean.Expr) := #[]) : Array (Option Lean.Expr) :=
  let arg (h : Lean.Expr) := if h.isAppOf c then none else some h
  let acc := if e.isAppOfArity ``Lwp.lwp 16 then
    idx.foldl (fun acc k => acc.push (arg (e.getArg! k))) acc else acc
  match e with
  | .app f x => lwpArgs idx c x (lwpArgs idx c f acc)
  | .lam _ t b _ | .forallE _ t b _ => lwpArgs idx c b (lwpArgs idx c t acc)
  | .mdata _ b | .proj _ _ b => lwpArgs idx c b acc
  | _ => acc

open Lean in
/-- The hypotheses of the applications of `Lwp.lwp` in `e`, in order, `none` for `Lwp.noHyp`. -/
meta def lwpHyps (e : Lean.Expr) : Array (Option Lean.Expr) := lwpArgs [9, 10] ``Lwp.noHyp e

open Lean in
/-- The call specifications of the applications of `Lwp.lwp` in `e`, in order, `none` for
`Lwp.noSpec`. -/
meta def lwpSpecs (e : Lean.Expr) : Array (Option Lean.Expr) := lwpArgs [8] ``Lwp.noSpec e

open Lean Elab Tactic Meta in
/-- `guard_lwp Q` fails unless the conclusion of the goal is `Q` up to unfolding and its
judgments carry the call specifications and hypotheses of those of `Q`, syntactically
(`Lwp.noSpec` and `Lwp.noHyp` in a plain one). -/
elab "guard_lwp " t:term : tactic => withMainContext do
  let q := (← instantiateMVars (← getMainTarget)).getAppArgs.back!
  let q' ← instantiateMVars (← Tactic.elabTermEnsuringType t (← inferType q))
  unless ← isDefEq q q' do
    throwError "guard_lwp: the conclusion is{indentExpr q}\nnot{indentExpr q'}"
  unless lwpHyps q == lwpHyps q' && lwpSpecs q == lwpSpecs q' do
    throwError "guard_lwp: the hypotheses in{indentExpr q}\ndiffer from those in{indentExpr q'}"

open Lean Elab Tactic Meta in
/-- `guard_lwp_plain` fails unless the conclusion of the goal has a judgment and all its
judgments are plain. -/
elab "guard_lwp_plain" : tactic => withMainContext do
  let q := (← instantiateMVars (← getMainTarget)).getAppArgs.back!
  let hs := lwpHyps q
  unless !hs.isEmpty && hs.all Option.isNone && (lwpSpecs q).all Option.isNone do
    throwError "guard_lwp_plain: not every judgment is plain in{indentExpr q}"

open Lean Elab Tactic Meta in
/-- `guard_lwp_hyps h` fails unless the conclusion of the goal has a judgment and all its
judgments carry the hypotheses `⟨h, h⟩`, syntactically. -/
elab "guard_lwp_hyps " t:term : tactic => withMainContext do
  let q := (← instantiateMVars (← getMainTarget)).getAppArgs.back!
  let h ← instantiateMVars (← Tactic.elabTerm t none)
  let hs := lwpHyps q
  unless !hs.isEmpty && hs.all (· == some h) do
    throwError "guard_lwp_hyps: not every judgment carries{indentExpr h}\nin{indentExpr q}"

example (K : Ectx) [Language.Context (fill (Expr := Expr) K)] (h : ∀ v, Ψ v ⊢ Φ v) :
    (|={E}=>m lwp.pre s (fun i E e Φ => lWP e @ s; i; E {{ Φ }}) i E e
      (fun v => lWP (fill K ((v : Val) : Expr)) @ s; i; E {{ Ψ }})) ⊢
      lWP (fill K e) @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_mono h)
  guard_lwp lWP (fill K e) @ s; i; E {{ Ψ }}
  refine Entails.trans ?_ (lwp_bind K)
  guard_lwp lWP e @ s; i; E {{ v, lWP (fill K ((v : Val) : Expr)) @ s; i; E {{ Ψ }} }}
  iintro H
  imod H
  istop
  guard_lwp lWP e @ s; i; E {{ v, lWP (fill K ((v : Val) : Expr)) @ s; i; E {{ Ψ }} }}
  exact lwp_step_intro

/-- A plain hypothesis closes a goal at any hypotheses. -/
example {r g : lwp.Hyp Expr Val GF} :
    lWP e @ s; i; E {{ Φ }} ⊢ lWP⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iexact H

/-! The premises of the lifting lemmas at a plain goal are plain. -/

example (he : toVal e = none) : iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_step_nodes he)
  guard_lwp_plain
  exact false_elim

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_step he hkeep)
  guard_lwp_plain
  exact false_elim

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_step_si he hkeep)
  guard_lwp_plain
  exact false_elim

example (he : toVal e = none) : iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_step_nodes_si_late he)
  guard_lwp_plain
  exact false_elim

example (he : toVal e = none) : iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_step_nodes_fupd he)
  guard_lwp_plain
  exact false_elim

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_atomic_step (E₂ := E) he hkeep)
  guard_lwp_plain
  exact false_elim

example [Inhabited State] {ς : ThreadId → Expr → IProp GF} [PureExecSI ς i] {e₂ : Expr}
    (hsafe : ∀ σ₁, s.PureSafe e σ₁)
    (hdet : ∀ σ₁ es e₂' σ₂ efs, primStep (e, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = [])
    (hkeep : KeepsCrashed (Ectx := Ectx) i e) (hng : NeverGranted (Ectx := Ectx) (Idx := Idx) i e) :
    iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_pure_det_step_no_fork (ς := ς) E hsafe hdet hkeep hng)
  guard_lwp_plain
  exact false_elim

example [Inhabited State] {ς : ThreadId → Expr → IProp GF} [PureExecSI ς i] {e₂ : Expr}
    [Language.PureExec True 2 e e₂]
    (hkeep : ∀ e e' : Expr, Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ e e' : Expr, Language.PurePrimStep e e' →
      NeverGranted (Ectx := Ectx) (Idx := Idx) i e) :
    iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_pure_step (ς := ς) 2 (by omega) E trivial hkeep hng)
  guard_lwp_plain
  exact false_elim

/-! ## Loops -/

section Loop

variable {A : Type} {I : A → IProp GF} {f : A → A}

/-- A loop: one step of `e x` under `I x` reaches `e (f x)` under `I (f x)`, at any
continuation `X`. -/
example {e : A → Expr}
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x,
      I x ∗ (I (f x) -∗ X i E (e (f x)) Φ) ⊢ lwp.pre s X i E (e x) Φ) :
    ⊢ ∀ x, I x -∗ lWP (e x) @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ lwp_coind
  iintro - !> %g - #CIH %x HI
  iapply lwp_step_intro
  iapply hstep
  iframe HI
  iintro HI
  iapply lwp_base
  iapply CIH $$ HI

/-- A loop whose body runs `a x` with a plain specification, in the context `K`, before the
recursive call. -/
example {Q : A → Val → IProp GF} {a : A → Expr} (K : Ectx)
    [Language.Context (fill (Expr := Expr) K)]
    (hspec : ∀ x (Ψ : Val → IProp GF),
      I x ⊢ (∀ v, Q x v -∗ Ψ v) -∗ lWP (a x) @ s ; i ; E {{ Ψ }})
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x v,
      Q x v ∗ (I (f x) -∗ X i E (fill K (a (f x))) Φ) ⊢
        lwp.pre s X i E (fill K ((v : Val) : Expr)) Φ) :
    ⊢ ∀ x, I x -∗ lWP (fill K (a x)) @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ lwp_coind
  iintro - !> %g - #CIH %x HI
  iapply lwp_bind K
  iapply hspec $$ HI
  iintro %v HQ
  iapply lwp_step_intro
  iapply hstep
  iframe HQ
  iintro HI
  iapply lwp_base
  iapply CIH $$ HI

/-- A loop whose body runs the atomic `a x` inside the invariant `inv N P`: the goal at the
inner mask is plain and the continuation keeps the hypothesis of the loop. -/
example {Q : A → Val → IProp GF} {a : A → Expr} (K : Ectx)
    [Language.Context (fill (Expr := Expr) K)] [∀ x, Language.Atomic ↑s (a x)]
    (N : Namespace) (hN : ↑N ⊆ E) (P : IProp GF) {t : GF.I} [HasRank P t]
    (hatom : ∀ x (Ψ : Val → IProp GF),
      P ∗ I x ⊢ (∀ v, P -∗ Q x v -∗ Ψ v) -∗ lWP (a x) @ s ; i ; (E \ ↑N) {{ Ψ }})
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x v,
      Q x v ∗ (I (f x) -∗ X i E (fill K (a (f x))) Φ) ⊢
        lwp.pre s X i E (fill K ((v : Val) : Expr)) Φ) :
    inv N P ⊢ ∀ x, I x -∗ lWP (fill K (a x)) @ s; i; E {{ Φ }} := by
  iintro #Hinv
  iapply lwp_coind
  iintro !> %g - #CIH %x HI
  iapply lwp_bind K
  iinv Hinv with HP
  guard_lwp lWP (a x) @ s; i; (E \ ↑N) {{ v, |={E \ ↑N}=> P ∗
    lWP⟨Lwp.noHyp (IProp GF) Expr Stuckness ThreadId, g⟩ (fill K ((v : Val) : Expr)) @ s; i; E
      {{ Φ }} }}
  iapply hatom $$ [HP HI]
  · iframe
  iintro %v HP HQ
  imodintro
  iframe HP
  iapply lwp_step_intro
  iapply hstep
  iframe HQ
  iintro HI
  iapply lwp_base
  iapply CIH $$ HI

/-- A loop whose step is a pure step of `e x` to `e (f x)`, taken by
`lwp_lift_pure_det_step_no_fork` and paid from the bill that `I x` holds: the reduct is at the
guarded hypothesis, where the loop's hypothesis closes it. -/
example [Inhabited State] {ς : ThreadId → Expr → IProp GF} [PureExecSI ς i] {e : A → Expr}
    (hsafe : ∀ x σ₁, s.PureSafe (e x) σ₁)
    (hdet : ∀ x σ₁ es e₂ σ₂ efs, primStep (e x, σ₁) es (e₂, σ₂, efs) →
      σ₂ = σ₁ ∧ e₂ = e (f x) ∧ efs = [])
    (hkeep : ∀ x, KeepsCrashed (Ectx := Ectx) i (e x))
    (hng : ∀ x, NeverGranted (Ectx := Ectx) (Idx := Idx) i (e x))
    (hpay : ∀ x, I x ⊢ ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
      (thCarriers i G -∗ Wit.creds R -∗ I (f x))) :
    ⊢ ∀ x, ς i (e x) ∗ I x -∗ lWP (e x) @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_coind (I := fun x => iprop(ς i (e x) ∗ I x)))
  iintro - !> %g - #CIH %x ⟨Hς, HI⟩
  iapply lwp_lift_pure_det_step_no_fork (ς := ς) E (hsafe x) (hdet x) (hkeep x) (hng x)
  guard_lwp_hyps g
  icases hpay x $$ HI with ⟨%G, HG, HF, %R, HR, HI⟩
  imodintro
  iframe Hς HG HF
  iexists R
  iframe HR
  iintro Hς HG HW
  ispecialize HI $$ HG HW
  imodintro
  imodintro
  iapply lwp_base
  iapply CIH
  iframe

/-- The same loop by `lwp_pure_step`, one step at a time. -/
example [Inhabited State] {ς : ThreadId → Expr → IProp GF} [PureExecSI ς i] {e : A → Expr}
    [hex : ∀ x, Language.PureExec True 1 (e x) (e (f x))]
    (hkeep : ∀ e e' : Expr, Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ e e' : Expr, Language.PurePrimStep e e' →
      NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
    (hpay : ∀ x, I x ⊢ ∃ G, thCarriers i G ∗ Obl.fuels G 1 ∗ ∃ R, Wit.layers R ∗
      (thCarriers i G -∗ Wit.creds R -∗ I (f x))) :
    ⊢ ∀ x, ς i (e x) ∗ I x -∗ lWP (e x) @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_coind (I := fun x => iprop(ς i (e x) ∗ I x)))
  iintro - !> %g - #CIH %x ⟨Hς, HI⟩
  iapply lwp_pure_step (ς := ς) 1 Nat.one_pos E trivial hkeep hng
  guard_lwp_hyps g
  simp only [Nat.repeat]
  iframe Hς
  icases hpay x $$ HI with ⟨%G, HG, HF, %R, HR, HI⟩
  imodintro
  iframe HG HF
  iexists R
  iframe HR
  iintro HG HW
  ispecialize HI $$ HG HW
  imodintro
  imodintro
  iintro Hς
  imodintro
  iapply lwp_base
  iapply CIH
  iframe

/-! ## Loops at the Lean level -/

/-- A configuration that steps to itself under `P`, by `lwp_cofix` at the family that holds `P`
at it. -/
example {P : IProp GF}
    (hstep : ∀ X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF,
      P ∗ (P -∗ X i E e Φ) ⊢ lwp.pre s X i E e Φ) :
    P ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans (and_intro (pure_intro rfl) .rfl)
    (lwp_cofix (l := fun a => iprop(⌜a = (i, E, e, Φ)⌝ ∧ P)) fun g' _ hl a => ?_)
  iintro ⟨%ha, HP⟩
  subst ha
  iapply lwp_step_intro
  iapply hstep
  iframe HP
  iintro HP
  iapply lwp_base
  iapply (NoStepIndex.Lattice.pi_le_iff_entails.1 hl (i, E, e, Φ))
  isplit
  · ipureintro
    rfl
  · iexact HP

/-- The first loop of `## Loops`, by `lwp_cofix_indexed`: the hypothesis of the loop is the
entailment `hI`. -/
example {e : A → Expr}
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x,
      I x ∗ (I (f x) -∗ X i E (e (f x)) Φ) ⊢ lwp.pre s X i E (e x) Φ) (x : A) :
    I x ⊢ lWP (e x) @ s; i; E {{ Φ }} := by
  refine lwp_cofix_indexed (i := fun _ => i) (E := fun _ => E) (Φ := fun _ => Φ)
    (fun g' _ hI x => ?_) x
  iintro HI
  iapply lwp_step_intro
  iapply hstep
  iframe HI
  iintro HI
  iapply lwp_base
  iapply hI $$ HI

/-! ## Loops by the tactic `lwp_coind` -/

/-- One generalized variable, at a plain goal: the fresh hypothesis is the guarded one. -/
example {e : A → Expr}
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x,
      I x ∗ (I (f x) -∗ X i E (e (f x)) Φ) ⊢ lwp.pre s X i E (e x) Φ) (x : A) :
    I x ⊢ lWP (e x) @ s; i; E {{ Φ }} := by
  iintro HI
  lwp_coind as IH generalizing %x
  guard_lwp lWP⟨Lwp.noHyp (IProp GF) Expr Stuckness ThreadId, g⟩ (e x) @ s; i; E {{ Φ }}
  iapply lwp_step_intro
  guard_lwp_hyps g
  iapply hstep
  iframe HI
  iintro HI
  iapply IH $$ %(f x) HI

/-- No generalized variable, with an intuitionistic hypothesis that stays. -/
example {e : Expr} {P : IProp GF} (x : A)
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF),
      □ P ∗ I x ∗ (I x -∗ X i E e Φ) ⊢ lwp.pre s X i E e Φ) :
    □ P ∗ I x ⊢ lWP e @ s; i; E {{ Φ }} := by
  iintro ⟨#HP, HI⟩
  lwp_coind as IH
  iapply lwp_step_intro
  iapply hstep
  iframe HP HI
  iintro HI
  iapply IH $$ HI

/-- A recursive call in the context `K`: the postcondition is generalized, and `IH` is used at
the postcondition that `lwp_bind` gives. -/
example {Φ Q : Val → IProp GF} {e : A → Expr} (K : Ectx)
    [Language.Context (fill (Expr := Expr) K)]
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) Φ x,
      I x ∗ (I (f x) -∗ X i E (fill K (e (f x))) Φ) ⊢ lwp.pre s X i E (e x) Φ)
    (hK : ∀ v, Q v ⊢ lWP (fill K ((v : Val) : Expr)) @ s ; i ; E {{ Q }}) (x : A) :
    I x ∗ (∀ v, Q v -∗ Φ v) ⊢ lWP (e x) @ s; i; E {{ Φ }} := by
  iintro ⟨HI, HΦ⟩
  lwp_coind as IH generalizing %Φ %x
  iapply lwp_step_intro
  iapply hstep
  iframe HI
  iintro HI
  iapply lwp_bind K
  iapply IH $$ %_ %(f x) HI
  iintro %v HQ
  iapply lwp_plain
  iapply lwp_wand $$ [HQ] HΦ
  iapply hK $$ HQ

/-- A loop nested in a loop: the inner loop's exit restarts the outer one, whose `IH₁` is at the
hypothesis of the outer loop and is restated at the inner one by `lwp_hyp_mono hg hg`. -/
example {J : A → IProp GF} {eo ei : A → Expr}
    (hout : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x,
      I x ∗ (J x -∗ X i E (ei x) Φ) ⊢ lwp.pre s X i E (eo x) Φ)
    (hin : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x,
      J x ∗ ((J x -∗ X i E (ei x) Φ) ∧ (I (f x) -∗ X i E (eo (f x)) Φ)) ⊢
        lwp.pre s X i E (ei x) Φ) (x : A) :
    I x ⊢ lWP (eo x) @ s; i; E {{ Φ }} := by
  iintro HI
  lwp_coind as IH₁ generalizing %x
  iapply lwp_step_intro
  iapply hout
  iframe HI
  iintro HJ
  lwp_coind as IH₂ with g₂ hg
  guard_lwp lWP⟨g, g₂⟩ (ei x) @ s; i; E {{ Φ }}
  iapply lwp_step_intro
  iapply hin
  iframe HJ
  isplit
  · iintro HJ
    iapply IH₂ $$ HJ
  · iintro HI
    iapply lwp_hyp_mono hg hg
    iapply IH₁ $$ %(f x) HI

/-! ## Loops against a call specification -/

/-- The tactic at `lWP[J]`: the fresh hypothesis is at the specification of the goal, and a
step of the loop is a call of `J` whose continuation is the loop again. -/
example {J : lwp.CallSpec Expr Val GF} {e : A → Expr}
    (hcall : ∀ (W : lwp.Hyp Expr Val GF) x,
      I x ∗ (I (f x) -∗ W (i, E, e (f x), Φ)) ⊢ J.call W (i, E, e x, Φ)) (x : A) :
    I x ⊢ lWP[J] (e x) @ s; i; E {{ Φ }} := by
  iintro HI
  lwp_coind as IH generalizing %x
  guard_lwp lWP[J]⟨Lwp.noHyp (IProp GF) Expr Stuckness ThreadId, g⟩ (e x) @ s; i; E {{ Φ }}
  iapply lwp_call
  iapply hcall
  iframe HI
  iintro HI
  iapply IH $$ %(f x) HI

/-- A plain specification closes a goal at any call specification and hypotheses, and so does a
plain judgment at the same call specification. -/
example {J : lwp.CallSpec Expr Val GF} {r g : lwp.Hyp Expr Val GF} :
    lWP e @ s; i; E {{ Φ }} ∗ (lWP[J] e @ s; i; E {{ Φ }} -∗ True) ⊢
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro ⟨H, -⟩
  iexact H

example {J : lwp.CallSpec Expr Val GF} {r g : lwp.Hyp Expr Val GF} :
    lWP[J] e @ s; i; E {{ Φ }} ⊢ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iexact H

/-- error: lwp_coind: the goal is not a judgment `lWP[J]⟨r, g⟩ e`:
  iprop(True) -/
#guard_msgs in
example : ⊢@{IProp GF} iprop(True) := by
  lwp_coind as IH

/-- error: lwp_coind: the goal is not a family at a fixed thread and mask:
  iprop(∀ E, lWP e @ s ; i ; E {{ Φ }}) -/
#guard_msgs in
example (E : CoPset) : ⊢ lWP e @ s; i; E {{ Φ }} := by
  lwp_coind as IH generalizing %E

end Loop

end LantanaTest.ProgramLogic.Coind

/-! ## The lifting lemmas of a language with evaluation contexts and of owned actions -/

namespace LantanaTest.ProgramLogic.Coind

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (toVal Language EctxLanguage EvContext)

section Ectx

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [EctxLanguage Expr Ectx State Event Val] [Crash Expr State Event Val]
variable {Idx : Type} [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
  [TemporalInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → IProp GF}

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_base_step he hkeep)
  guard_lwp_plain
  exact false_elim

end Ectx

section Owned

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
variable {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [Fairness.OwnedActions Idx Expr State]
  [LantanaGS Expr State Event Val GF] [TemporalInterp Expr State Event GF]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → IProp GF}

example (he : toVal e = none) : iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_step_nodes_si_owned he)
  guard_lwp_plain
  exact false_elim

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ lWP e @ s; i; E {{ Φ }} := by
  refine Entails.trans ?_ (lwp_lift_step_or_crashed_fupd_mupd_owned he hkeep)
  guard_lwp_plain
  exact false_elim

end Owned

end LantanaTest.ProgramLogic.Coind
