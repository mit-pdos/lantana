/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre
public import Lantana.BaseLogic.Invariants

/-! Tests for `lWP` with coinduction hypotheses, over an arbitrary language: a plain goal stays
plain through the rules (checked by `guard_lwp`, which compares the hypotheses of the judgments
syntactically); a loop by `lwp_coind`, `lwp_step_intro` and `lwp_base`; a plain specification
applied inside the loop; an invariant opened around an atomic expression inside the loop. -/

namespace LantanaTest.Coind

open Iris Iris.BI Iris.ProofMode Lantana
open NoStepIndex (HasRank)
open Iris.ProgramLogic (Language EvContext)
open Iris.ProgramLogic.EvContext (fill)

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
variable {Idx : Type} [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
  [TemporalInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ Ψ : Val → IProp GF}

/-! ## A plain goal stays plain -/

open Lean in
/-- The hypotheses of the applications of `Lwp.lwp` in `e`, in order, `none` for `Lwp.noHyp`. -/
meta partial def lwpHyps (e : Lean.Expr) (acc : Array (Option Lean.Expr) := #[]) :
    Array (Option Lean.Expr) :=
  let hyp (h : Lean.Expr) := if h.isAppOf ``Lwp.noHyp then none else some h
  let acc := if e.isAppOfArity ``Lwp.lwp 14 then
    (acc.push (hyp (e.getArg! 7))).push (hyp (e.getArg! 8)) else acc
  match e with
  | .app f x => lwpHyps x (lwpHyps f acc)
  | .lam _ t b _ | .forallE _ t b _ => lwpHyps b (lwpHyps t acc)
  | .mdata _ b | .proj _ _ b => lwpHyps b acc
  | _ => acc

open Lean Elab Tactic Meta in
/-- `guard_lwp Q` fails unless the conclusion of the goal is `Q` up to unfolding and its
judgments carry the hypotheses of those of `Q`, syntactically (`Lwp.noHyp` in a plain one). -/
elab "guard_lwp " t:term : tactic => withMainContext do
  let q := (← instantiateMVars (← getMainTarget)).getAppArgs.back!
  let q' ← instantiateMVars (← Tactic.elabTermEnsuringType t (← inferType q))
  unless ← isDefEq q q' do
    throwError "guard_lwp: the conclusion is{indentExpr q}\nnot{indentExpr q'}"
  unless lwpHyps q == lwpHyps q' do
    throwError "guard_lwp: the hypotheses in{indentExpr q}\ndiffer from those in{indentExpr q'}"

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
example [FullDomain GF] {Q : A → Val → IProp GF} {a : A → Expr} (K : Ectx)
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

end Loop

end LantanaTest.Coind
