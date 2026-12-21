-- Ported (lane F2): the loops by coinduction, by the lemmas and by the tactic, went to
-- `LantanaTest/ProofMode/Cofix.lean` (the tactic `lwp_cofix`); the loop with an invariant inside
-- went there too. The first example (bind and an update at a plain goal) is covered by
-- `LantanaTest/ProgramLogic/WeakestPre/WeakestPre.lean`. Left here: the premises of the lifting
-- lemmas at a plain goal, and the two loops by a pure step (lifting).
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

/-! # Tests of `lWP` with coinduction hypotheses

Over an arbitrary language: a plain goal stays plain through the rules and the lifting lemmas
(checked by `guard_lwp` and `guard_lwp_plain`, which compare the hypotheses of the judgments
syntactically); loops by the lemma `lwp_coind`, with a plain specification, an invariant or a
lifting lemma inside; loops by `lwp_cofix` and `lwp_cofix_indexed`; and loops by the tactic
`lwp_coind`, also nested and against a call specification.
See `Lantana/ProgramLogic/Coind.lean`. -/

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

/-! ## Loops by a pure step -/

section Loop

variable {A : Type} {I : A → IProp GF} {f : A → A}

/-- A loop whose step is a pure step, taken by `lwp_lift_pure_det_step_no_fork` and paid from the
bill that `I x` holds: the reduct is at the guarded hypothesis, which the loop's closes. -/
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
