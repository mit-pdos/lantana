module

public import NoStepIndex.HeapLang.Reshape
public import NoStepIndex.HeapLang.Total

/-! # HeapLang: tactics and sequencing

Tactics of the proof mode, for `pwp`, `gwp` and `twp` goals alike: `hl_pure` takes the next pure
step (`hl_pure_step`) and normalises the expression (substitution, arithmetic) with `hl_norm`
(lemmas in `HeapLangSimp`); `hl_pures` repeats it; `hl_rec` β-reduces a call of a named function;
`hl_bind` focuses on the next redex (the innermost one); `hl_value` finishes at a value. A `pwp`
goal stays one (its redex focused at the empty hypothesis); a `gwp` goal keeps its hypotheses
through `hl_bind`, and after a step its guarded hypothesis is usable at once. `hl_rec_release` is
`hl_rec` after which the guarded hypothesis is usable at once (`gwp_rec_reshape`), also from a
`pwp` goal. Each fails cleanly when it does not apply (`hl_strict`). `hl_pures_to_closure` is
`hl_pures` that stops before a closure expression that is not applied at once
(`hl_closure_guard`), where a table of closures registers the closure.

Sequencing `e₁; e₂` binds the whole first expression (the sequence is a call of a closure, and
`hl_bind` would focus inside `e₁`): `gwp_seq` at the hypotheses of the goal, `pwp_seq` with the
first expression at `⊥` (and `twp_seq`, `HeapLang/Total.lean`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Exp Val} {E : NSet Nm}
  {Φ : Val → PROP}

/-! ## Normalising expressions

After a β-step the expression contains substitutions, and after a binary operation an
evaluation; `hl_norm` computes them with the rewriting rules below (they are stated with
`ofVal`, the form the notation `hl(...)` produces). -/

namespace HeapLangSimp
open HeapLang (Exp)

variable {x : String} {v w : Val} {e e₀ e₁ e₂ : Exp}

/-- Substituting for the anonymous binder does nothing. -/
theorem subst_anon : Exp.subst .anon v e = e := rfl
/-- A value is closed. -/
theorem subst_ofVal : Exp.subst (.named x) v (ofVal w) = ofVal w := rfl
/-- The substituted variable. -/
theorem subst_var_eq : Exp.subst (.named x) v (.var x) = ofVal v := by
  simp [Exp.subst, Exp.substStr]
/-- Another variable. -/
theorem subst_var_ne {y : String} (h : x ≠ y) : Exp.subst (.named x) v (.var y) = .var y := by
  simp [Exp.subst, Exp.substStr, h]
/-- A function binding the variable shadows it. -/
theorem subst_rec_eq {f y : Binder} (h : Binder.named x = f ∨ Binder.named x = y) :
    Exp.subst (.named x) v (.rec_ f y e) = .rec_ f y e := by
  simp only [Exp.subst, Exp.substStr]; split <;> grind
/-- A function not binding the variable. -/
theorem subst_rec_ne {f y : Binder} (h₁ : Binder.named x ≠ f) (h₂ : Binder.named x ≠ y) :
    Exp.subst (.named x) v (.rec_ f y e) = .rec_ f y (e.subst (.named x) v) := by
  simp [Exp.subst, Exp.substStr, h₁, h₂]
/-! The other constructors: substitution goes into the subexpressions. -/

theorem subst_app : Exp.subst (.named x) v (.app e₁ e₂) =
    .app (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_unop {op : UnOp} : Exp.subst (.named x) v (.unop op e) =
    .unop op (e.subst (.named x) v) := rfl
theorem subst_binop {op : BinOp} : Exp.subst (.named x) v (.binop op e₁ e₂) =
    .binop op (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_if : Exp.subst (.named x) v (.if e₀ e₁ e₂) =
    .if (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_pair : Exp.subst (.named x) v (.pair e₁ e₂) =
    .pair (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_fst : Exp.subst (.named x) v (.fst e) = .fst (e.subst (.named x) v) := rfl
theorem subst_snd : Exp.subst (.named x) v (.snd e) = .snd (e.subst (.named x) v) := rfl
theorem subst_injL : Exp.subst (.named x) v (.injL e) = .injL (e.subst (.named x) v) := rfl
theorem subst_injR : Exp.subst (.named x) v (.injR e) = .injR (e.subst (.named x) v) := rfl
theorem subst_case : Exp.subst (.named x) v (.case e₀ e₁ e₂) =
    .case (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_allocN : Exp.subst (.named x) v (.allocN e₁ e₂) =
    .allocN (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_free : Exp.subst (.named x) v (.free e) = .free (e.subst (.named x) v) := rfl
theorem subst_load : Exp.subst (.named x) v (.load e) = .load (e.subst (.named x) v) := rfl
theorem subst_store : Exp.subst (.named x) v (.store e₁ e₂) =
    .store (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_cmpXchg : Exp.subst (.named x) v (.cmpXchg e₀ e₁ e₂) =
    .cmpXchg (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_xchg : Exp.subst (.named x) v (.xchg e₁ e₂) =
    .xchg (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_faa : Exp.subst (.named x) v (.faa e₁ e₂) =
    .faa (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_fork : Exp.subst (.named x) v (.fork e) = .fork (e.subst (.named x) v) := rfl

/-- The result of `pureExec_binop` on two integers. -/
theorem getD_eval_int {op : BinOp} {n₁ n₂ : Int} {w : Val} :
    (BinOp.eval op (.lit (.int n₁)) (.lit (.int n₂))).getD w =
      ((Val.lit <$> op.evalInt n₁ n₂).getD w) := by
  rw [HeapLang.BinOp.eval_lit_int]

end HeapLangSimp

/-! ## Tactics -/

/-- Normalise the expression of the goal: substitutions, binary operations on integer
literals, and the side conditions they produce. -/
macro "hl_norm" : tactic => `(tactic| isimp only [HeapLangSimp.subst_anon,
  HeapLangSimp.subst_ofVal, HeapLangSimp.subst_var_eq, HeapLangSimp.subst_var_ne,
  HeapLangSimp.subst_rec_eq, HeapLangSimp.subst_rec_ne, HeapLangSimp.subst_app,
  HeapLangSimp.subst_unop, HeapLangSimp.subst_binop, HeapLangSimp.subst_if,
  HeapLangSimp.subst_pair, HeapLangSimp.subst_fst, HeapLangSimp.subst_snd,
  HeapLangSimp.subst_injL, HeapLangSimp.subst_injR, HeapLangSimp.subst_case,
  HeapLangSimp.subst_allocN, HeapLangSimp.subst_free, HeapLangSimp.subst_load,
  HeapLangSimp.subst_store, HeapLangSimp.subst_cmpXchg, HeapLangSimp.subst_xchg,
  HeapLangSimp.subst_faa, HeapLangSimp.subst_fork, HeapLangSimp.getD_eval_int,
  HeapLang.BinOp.evalInt, Option.map_some, Option.getD_some, Option.map_eq_map, Int.reduceAdd,
  Int.reduceSub, Int.reduceMul, Int.reduceLE, Int.reduceLT, _root_.decide_true,
  _root_.decide_false, _root_.ne_eq, _root_.not_false_eq_true, _root_.not_true_eq_false,
  String.reduceEq, reduceCtorEq, HeapLang.Binder.named.injEq, _root_.or_true, _root_.true_or,
  _root_.or_false, _root_.false_or, Int.natCast_zero, Int.reduceEq, Int.reduceNe,
  _root_.eq_self_iff_true])

open Lean Elab Tactic in
/-- Run a tactic and fail if it reported an error. (`iapply` reports a failed instance search as
an error and keeps the instance as a goal, so `first` would not try the next alternative.) -/
elab "hl_strict " t:tactic : tactic => do
  let count : TacticM Nat := do
    return (← getThe Core.State).messages.toList.countP (·.severity == .error)
  let n ← count
  evalTactic t
  if (← count) > n then throwError "hl_strict: the tactic reported an error"

/-- Take the next pure step of the expression of a `pwp`, `gwp` or `twp` goal, inside its
evaluation context, without normalising. A `pwp` goal stays one; a `gwp` goal with the guarded
hypothesis `Y` becomes one at `Y` usable at once (`gwp_pure_reshape`). -/
macro "hl_pure_step" : tactic => `(tactic| first
  | hl_strict iapply pwp_pure_reshape trivial
  | hl_strict iapply pwp_pure_reshape rfl
  | hl_strict iapply gwp_pure_reshape trivial
  | hl_strict iapply gwp_pure_reshape rfl
  | hl_strict iapply twp_pure_reshape trivial
  | hl_strict iapply twp_pure_reshape rfl)

/-- β-reduce a call of a named function (a definition unfolding to a `rec` value) at the first
redex of a `pwp`, `gwp` or `twp` goal, keeping the recursive occurrences folded, and normalise.
The pure tactics do not unfold definitions, so `hl_pures` stops at such a call. A `pwp` goal stays
one (`hl_rec_release` makes its hypothesis usable at once instead). -/
macro "hl_rec" : tactic => `(tactic| ((first
  | hl_strict iapply pwp_rec_reshape (by rfl)
  | hl_strict iapply gwp_rec_reshape (by rfl)
  | hl_strict iapply twp_rec_reshape (by rfl)); try hl_norm))

/-- `hl_rec` on a `pwp` or `gwp` goal, after which the guarded hypothesis is usable at once
(`gwp_rec_reshape`): the first step of the proof of a recursive function by coinduction, after
which a recursive call is closed by the hypothesis (`gwp_base`), also under an evaluation context
(`hl_bind`, which keeps the hypotheses of a `gwp` goal). -/
macro "hl_rec_release" : tactic =>
  `(tactic| ((hl_strict iapply gwp_rec_reshape (by rfl)); try hl_norm))

/-- Take the next pure step of the expression of a `pwp`, `gwp` or `twp` goal, inside its
evaluation context (`hl_pure_step`), and normalise the result. -/
macro "hl_pure" : tactic => `(tactic| (hl_pure_step; try hl_norm))

/-- Take pure steps as long as possible. -/
macro "hl_pures" : tactic => `(tactic| repeat hl_pure)

open Lean Meta Elab Tactic in
/-- Fail when the first redex of the expression of a `pwp`, `gwp` or `twp` goal (`Reshape`) is a
closure expression `rec f x := e` that is not applied at once, that is, not the function of an
application (the `λ` of a `let` or of a sequence is applied at once). Such a closure expression
is where a table of closures registers the closure (`Closures.pwp_fn_create`): its pure step
makes the closure value with no registration. Succeeds, doing nothing, on any other goal. -/
elab "hl_closure_guard" : tactic => withMainContext do
  let some Q := (← instantiateMVars (← getMainTarget)).consumeMData.getAppArgs.back? | return
  let exp := mkConst ``Iris.HeapLang.Exp
  let some e ← Q.getAppArgs.findM? fun a =>
    return (← whnfR (← inferType a)).isConstOf ``Iris.HeapLang.Exp | return
  let ctx ← mkFreshExprMVar (← mkArrow exp exp)
  let r ← mkFreshExprMVar exp
  let some _ ← synthInstance? (mkApp3 (mkConst ``NoStepIndex.Reshape) e ctx r) | return
  unless (← instantiateMVars r).isAppOf ``Iris.HeapLang.Exp.rec_ do return
  let applied ← lambdaTelescope (← instantiateMVars ctx) fun xs b => do
    return ((← Core.betaReduce b).find? fun t =>
      t.isAppOfArity ``Iris.HeapLang.Exp.app 2 && t.appFn!.appArg! == xs[0]!).isSome
  unless applied do
    throwError "hl_closure_guard: the first redex is a closure expression that is not applied"

/-- `hl_pures`, stopping before a closure expression that is not applied at once
(`hl_closure_guard`): the steps up to a creation of a closure, which a pure step would pass
without registering it. -/
macro "hl_pures_to_closure" : tactic => `(tactic| repeat (hl_closure_guard; hl_pure))

/-- Focus a `pwp`, `gwp` or `twp` goal on the first redex of its expression. For a `pwp` goal the
redex is at the empty hypothesis (`pwp_bind_reshape`); for a `gwp` goal it keeps the hypotheses
(`gwp_bind_reshape`). -/
macro "hl_bind" : tactic => `(tactic| first
  | hl_strict iapply pwp_bind_reshape
  | hl_strict iapply gwp_bind_reshape
  | hl_strict iapply twp_bind_reshape)

/-- Finish a `pwp`, `gwp` or `twp` goal at a value: prove the postcondition (`gwp_value`, with
which a `pwp` goal unifies, or `twp_value`). -/
macro "hl_value" : tactic => `(tactic| first
  | hl_strict iapply gwp_value
  | hl_strict iapply twp_value)
/-! ## Sequencing

`hl_bind` focuses on the innermost redex, so it cannot focus on a call `f v w` of a function of
two arguments (its first redex is the partial application `f v`) to use the call's
specification. Sequencing `e₁; e₂` focuses on all of `e₁`. -/

section seq

variable {e₁ e₂ : Exp}

/-- Sequencing at all hypotheses: `e₁; e₂` runs `e₁` to a value, which is dropped, then `e₂`,
both at the hypotheses of the goal (`gwp_bind`, then the two pure steps of the sequence at the
same hypotheses, `wpPre_fp_pure_reshape`). For a `gwp` goal, or for a first expression that uses
the coinduction hypothesis; for a first expression proved by a specification at `⊥`, `pwp_seq`. -/
theorem gwp_seq {r g : NSet Nm × Exp × (Val → PROP) → PROP} :
    gwp S d J r g E e₁ (fun _ => gwp S d J r g E e₂ Φ) ⊢ gwp S d J r g E hl(&e₁; &e₂) Φ := by
  haveI := ((Reshape.base (e := e₁)).item (Ki := .appR hl(λ _, &e₂))).context
  refine Entails.trans (gwp_mono fun v => ?_) (gwp_bind (fun x => ECtxItem.fill (.appR _) x))
  simp only [ECtxItem.fill]
  refine Entails.trans ?_
    (wpPre_fp_pure_reshape (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold trivial)
  refine Entails.trans ?_
    (wpPre_fp_pure_reshape (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold trivial)
  exact .rfl

/-- Sequencing with the first expression at the empty hypothesis (`gwp_seq` after `pwp_of_bot`):
for a first expression proved by a specification at `⊥` (a plain specification, such as that of
a call), the common case in a `pwp` goal. To keep the hypotheses in the first expression,
`gwp_seq`. -/
theorem pwp_seq {X : NSet Nm × Exp × (Val → PROP) → PROP} :
    pwp S d J ⊥ E e₁ (fun _ => pwp S d J X E e₂ Φ) ⊢ pwp S d J X E hl(&e₁; &e₂) Φ :=
  pwp_of_bot.trans gwp_seq

end seq

end NoStepIndex

end
