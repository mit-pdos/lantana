/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProofMode.Cofix
public import Lantana.ProgramLogic.WeakestPre.EctxLifting
public import Lantana.ProgramLogic.WeakestPre.OwnedActions

/-! # Tests of coinduction with the lifting lemmas

Over any language: a goal at the hypotheses `⊥ ⊥` stays at them through the lifting lemmas, whose
premises hold their judgments at `⊥ ⊥`, and so does a goal at the hypotheses `g g` (checked by
`guard_glwp_hyps`, which compares the hypotheses of the judgments syntactically); two loops by
`lwp_cofix` whose step is a pure step, by `glwp_lift_pure_det_step_no_fork` and by
`glwp_pure_step`, paid from the bill that the loop's invariant holds: the reduct is at the new
guarded hypothesis, where the coinduction hypothesis applies.
See `Lantana/ProgramLogic/WeakestPre/Lifting.lean` and `Lantana/ProofMode/Cofix.lean`. -/

@[expose] public section

namespace LantanaTest.ProofMode.CofixLifting

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language EvContext EctxLanguage)
open Iris.ProgramLogic.PrimStep (primStep Reducible)
open Ordinals (Ordinal)

open Lean in
/-- The hypotheses `r g` of the applications of `glwp` at its arity `n` in `e`, in order. -/
meta partial def glwpHyps (n : Nat) (e : Lean.Expr) (acc : Array (Lean.Expr × Lean.Expr) := #[]) :
    Array (Lean.Expr × Lean.Expr) :=
  let acc := if e.isAppOfArity ``glwp n then acc.push (e.getArg! (n - 6), e.getArg! (n - 5))
    else acc
  match e with
  | .app f x => glwpHyps n x (glwpHyps n f acc)
  | .lam _ t b _ | .forallE _ t b _ => glwpHyps n b (glwpHyps n t acc)
  | .mdata _ b | .proj _ _ b => glwpHyps n b acc
  | _ => acc

open Lean Elab Tactic Meta in
/-- `guard_glwp_hyps h` fails unless the conclusion of the goal has a judgment `glwp` and all its
judgments are at the hypotheses `h h`, syntactically. -/
elab "guard_glwp_hyps " t:term : tactic => withMainContext do
  let q ← instantiateMVars (← getMainTarget)
  let n ← forallTelescope (← getConstInfo ``glwp).type fun xs _ => pure xs.size
  let hs := glwpHyps n q
  let some (r, _) := hs[0]? | throwError "guard_glwp_hyps: no judgment in{indentExpr q}"
  let h ← instantiateMVars (← Term.elabTermEnsuringType t (← inferType r))
  unless hs.all fun (r, g) => r == h && g == h do
    throwError "guard_glwp_hyps: not every judgment is at{indentExpr h}\nin{indentExpr q}"

section Lifting

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-! ## A goal at `⊥ ⊥` stays at `⊥ ⊥`

The premises of the lifting lemmas at a goal at `⊥ ⊥` hold their judgments at `⊥ ⊥`. -/

example (he : toVal e = none) : iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_step_nodes he)
  guard_glwp_hyps ⊥
  exact false_elim

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_step he hkeep)
  guard_glwp_hyps ⊥
  exact false_elim

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_step_si he hkeep)
  guard_glwp_hyps ⊥
  exact false_elim

example (he : toVal e = none) : iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_step_nodes_si_late he)
  guard_glwp_hyps ⊥
  exact false_elim

example (he : toVal e = none) : iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_step_nodes_fupd he)
  guard_glwp_hyps ⊥
  exact false_elim

/-- The atomic step leaves no judgment but those of the forked threads. -/
example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_atomic_step (E₂ := E) he hkeep)
  guard_glwp_hyps ⊥
  exact false_elim

example [Inhabited State] {ς : ThreadId → Expr → iProp B GF} [PureExecSI (Ectx := Ectx) ς i]
    {e₂ : Expr} (hsafe : ∀ σ₁, Reducible (e, σ₁))
    (hdet : ∀ σ₁ es e₂' σ₂ efs, primStep (e, σ₁) es (e₂', σ₂, efs) →
      σ₂ = σ₁ ∧ e₂' = e₂ ∧ efs = [])
    (hkeep : KeepsCrashed (Ectx := Ectx) i e) (hng : NeverGranted (Ectx := Ectx) (Idx := Idx) i e) :
    iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_pure_det_step_no_fork (ς := ς) E hsafe hdet hkeep hng)
  guard_glwp_hyps ⊥
  exact false_elim

example [Inhabited State] {ς : ThreadId → Expr → iProp B GF} [PureExecSI (Ectx := Ectx) ς i]
    {e₂ : Expr} [Language.PureExec True 2 e e₂]
    (hkeep : ∀ e e' : Expr, Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ e e' : Expr, Language.PurePrimStep e e' →
      NeverGranted (Ectx := Ectx) (Idx := Idx) i e) :
    iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_pure_step (ς := ς) 2 (by omega) E trivial hkeep hng)
  guard_glwp_hyps ⊥
  exact false_elim

/-! ## Loops by a pure step -/

variable {A : Type} {I : A → iProp B GF} {f : A → A}

/-- A loop whose step is a pure step, taken by `glwp_lift_pure_det_step_no_fork` and paid from the
bill that `I x` holds: the reduct is at the new guarded hypothesis `g'`, where the coinduction
hypothesis applies. -/
example [Inhabited State] {ς : ThreadId → Expr → iProp B GF} [PureExecSI (Ectx := Ectx) ς i]
    {e : A → Expr} (hsafe : ∀ x σ₁, Reducible (e x, σ₁))
    (hdet : ∀ x σ₁ es e₂ σ₂ efs, primStep (e x, σ₁) es (e₂, σ₂, efs) →
      σ₂ = σ₁ ∧ e₂ = e (f x) ∧ efs = [])
    (hkeep : ∀ x, KeepsCrashed (Ectx := Ectx) i (e x))
    (hng : ∀ x, NeverGranted (Ectx := Ectx) (Idx := Idx) i (e x))
    (hpay : ∀ x, I x ⊢ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
      (thCarriers i D -∗ Wit.creds R -∗ I (f x))) (x : A) :
    ς i (e x) ∗ I x ⊢ glwp (Ectx := Ectx) β d J r g i E (e x) Φ := by
  iintro ⟨Hς, HI⟩
  lwp_cofix as IH generalizing %x
  iapply glwp_lift_pure_det_step_no_fork (ς := ς) E (hsafe x) (hdet x) (hkeep x) (hng x)
  guard_glwp_hyps g'
  icases hpay x $$ HI with ⟨%D, HD, HF, %R, HR, HI⟩
  imodintro
  iframe Hς HD HF
  iexists R
  iframe HR
  iintro Hς HD HW
  ispecialize HI $$ HD HW
  imodintro
  imodintro
  iapply IH $$ %(f x) Hς HI

/-- The same loop by `glwp_pure_step`, one step at a time. -/
example [Inhabited State] {ς : ThreadId → Expr → iProp B GF} [PureExecSI (Ectx := Ectx) ς i]
    {e : A → Expr} [hex : ∀ x, Language.PureExec True 1 (e x) (e (f x))]
    (hkeep : ∀ e e' : Expr, Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ e e' : Expr, Language.PurePrimStep e e' →
      NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
    (hpay : ∀ x, I x ⊢ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
      (thCarriers i D -∗ Wit.creds R -∗ I (f x))) (x : A) :
    ς i (e x) ∗ I x ⊢ glwp (Ectx := Ectx) β d J r g i E (e x) Φ := by
  iintro ⟨Hς, HI⟩
  lwp_cofix as IH generalizing %x
  iapply glwp_pure_step (ς := ς) 1 Nat.one_pos E trivial hkeep hng
  guard_glwp_hyps g'
  simp only [Nat.repeat]
  iframe Hς
  icases hpay x $$ HI with ⟨%D, HD, HF, %R, HR, HI⟩
  imodintro
  iframe HD HF
  iexists R
  iframe HR
  iintro HD HW
  ispecialize HI $$ HD HW
  imodintro
  imodintro
  iintro Hς
  imodintro
  iapply IH $$ %(f x) Hς HI

end Lifting

/-! ## The lifting lemmas of a language with evaluation contexts and of owned actions -/

section Ectx

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [EctxLanguage Expr Ectx State Event Val]
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_base_step he hkeep)
  guard_glwp_hyps ⊥
  exact false_elim

end Ectx

section Owned

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.OwnedActions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

example (he : toVal e = none) : iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_step_nodes_si_owned he)
  guard_glwp_hyps ⊥
  exact false_elim

example (he : toVal e = none) (hkeep : KeepsCrashed (Ectx := Ectx) i e) :
    iprop(False) ⊢ glwp (Ectx := Ectx) β d J ⊥ ⊥ i E e Φ := by
  refine Entails.trans ?_ (glwp_lift_step_or_crashed_fupd_mupd_owned he hkeep)
  guard_glwp_hyps ⊥
  exact false_elim

end Owned

end LantanaTest.ProofMode.CofixLifting
