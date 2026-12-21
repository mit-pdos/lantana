module

public import NoStepIndex.HeapLang.Total
public import Iris.HeapLang.Tactic

/-! # HeapLang: the lemmas of the tactics

The lemmas by which the tactics of `HeapLang/Tactics.lean` prove a goal `Δ ⊢ gwp β d J r g E e Φ`
or `Δ ⊢ twp β d E e Φ` at the evaluation context `K` that they find (Iris-Lean's `tac_wp_*`), and
the simp set `wp_expr_simp` of the expressions. A step of a `gwp` goal, pure or atomic, ends at the
hypotheses `g g`, so the guarded hypothesis is usable after it, as a step strips the later from
Iris's Löb hypothesis; a bind at `r = ⊥` of an expression that is not a value does the same
(`tac_gwp_bind_guarded`). A law that gives back the resource it reads takes it from either context
(`tac_gwp_read`), so a load finds a persistent `l ↦□ v`.

## Main statements
`tac_gwp_bind`, `tac_gwp_bind_guarded`, `tac_gwp_pure`, `tac_gwp_atomic`, `tac_gwp_read`,
`gwp_fork_guarded`, `tac_pure_step`, `pureExec_binop` -/

@[expose] public section

namespace NoStepIndex
open Iris BI
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val ECtxItem BinOp UnOp Binder)
open ToVal (ofVal)
open scoped HeapLangNotation
open Ordinals (Ordinal)

/-! ## The simp set of the expressions

Iris-Lean's lemmas `subst_*` (`Iris/HeapLang/ProofMode.lean`), restated because that module loads
Iris-Lean's step-indexed weakest precondition, and the evaluations on integer literals. -/

namespace HeapLangSimp

variable {x : String} {v v' : Val} {e e₀ e₁ e₂ : Exp}

@[wp_expr_simp] theorem subst_anon : Exp.subst .anon v e = e := rfl
@[wp_expr_simp] theorem subst_ofVal : Exp.subst (.named x) v (ofVal v') = ofVal v' := rfl
@[wp_expr_simp] theorem subst_var_eq : Exp.subst (.named x) v (.var x) = ofVal v := by
  simp [Exp.subst, Exp.substStr]
@[wp_expr_simp] theorem subst_var_neq {y : String} (h : x ≠ y) :
    Exp.subst (.named x) v (.var y) = .var y := by
  simp [Exp.subst, Exp.substStr, h]
@[wp_expr_simp] theorem subst_rec_eq {f y : Binder}
    (h : Binder.named x = f ∨ Binder.named x = y) :
    Exp.subst (.named x) v (.rec_ f y e) = .rec_ f y e := by
  simp only [Exp.subst, Exp.substStr]; split <;> grind
@[wp_expr_simp] theorem subst_rec_neq {f y : Binder} (h₁ : Binder.named x ≠ f)
    (h₂ : Binder.named x ≠ y) :
    Exp.subst (.named x) v (.rec_ f y e) = .rec_ f y (e.subst (.named x) v) := by
  simp [Exp.subst, Exp.substStr, h₁, h₂]
/-! The other constructors: substitution goes into the subexpressions. -/

@[wp_expr_simp] theorem subst_app : Exp.subst (.named x) v (.app e₁ e₂) =
    .app (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_unop {op : UnOp} : Exp.subst (.named x) v (.unop op e) =
    .unop op (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_binop {op : BinOp} : Exp.subst (.named x) v (.binop op e₁ e₂) =
    .binop op (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_if : Exp.subst (.named x) v (.if e₀ e₁ e₂) =
    .if (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_pair : Exp.subst (.named x) v (.pair e₁ e₂) =
    .pair (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_fst : Exp.subst (.named x) v (.fst e) =
    .fst (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_snd : Exp.subst (.named x) v (.snd e) =
    .snd (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_injL : Exp.subst (.named x) v (.injL e) =
    .injL (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_injR : Exp.subst (.named x) v (.injR e) =
    .injR (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_case : Exp.subst (.named x) v (.case e₀ e₁ e₂) =
    .case (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_allocN : Exp.subst (.named x) v (.allocN e₁ e₂) =
    .allocN (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_free : Exp.subst (.named x) v (.free e) =
    .free (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_load : Exp.subst (.named x) v (.load e) =
    .load (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_store : Exp.subst (.named x) v (.store e₁ e₂) =
    .store (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_cmpXchg : Exp.subst (.named x) v (.cmpXchg e₀ e₁ e₂) =
    .cmpXchg (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_xchg : Exp.subst (.named x) v (.xchg e₁ e₂) =
    .xchg (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_faa : Exp.subst (.named x) v (.faa e₁ e₂) =
    .faa (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_fork : Exp.subst (.named x) v (.fork e) =
    .fork (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_newProph : Exp.subst (.named x) v .newProph = .newProph := rfl
@[wp_expr_simp] theorem subst_resolve : Exp.subst (.named x) v (.resolve e₀ e₁ e₂) =
    .resolve (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
/-! The formers that are definitions, `assert(e)` and the stuck expression that it unfolds to
(Iris-Lean's `Exp.assert_subst` and `Exp.stuck_subst`). -/

@[wp_expr_simp] theorem subst_assert : Exp.subst (.named x) v (Exp.assert e) =
    Exp.assert (e.subst (.named x) v) := rfl
@[wp_expr_simp] theorem subst_stuck : Exp.subst (.named x) v Exp.stuck = Exp.stuck := rfl

@[wp_expr_simp] theorem getD_eval_int {op : BinOp} {n₁ n₂ : Int} {v : Val} :
    (BinOp.eval op (.lit (.int n₁)) (.lit (.int n₂))).getD v =
      ((Val.lit <$> op.evalInt n₁ n₂).getD v) := by
  rw [HeapLang.BinOp.eval_lit_int]

end HeapLangSimp

/-! The library lemmas of the set: the side conditions of the substitutions, the evaluation of a
binary operation, and the test of a conditional on a comparison. -/

attribute [wp_expr_simp] HeapLang.BinOp.evalInt Option.map_some Option.getD_some
  Option.map_eq_map _root_.decide_true _root_.decide_false _root_.ne_eq _root_.not_false_eq_true
  _root_.not_true_eq_false HeapLang.Binder.named.injEq _root_.or_true _root_.true_or
  _root_.or_false _root_.false_or _root_.eq_self_iff_true

/-! The evaluations on literals, as simprocs of the set. -/

/-- The sum of two integer literals, Lean's `Int.reduceAdd`. -/
dsimproc [wp_expr_simp] wpReduceAdd ((_ + _ : Int)) := Int.reduceAdd
/-- The difference of two integer literals, Lean's `Int.reduceSub`. -/
dsimproc [wp_expr_simp] wpReduceSub ((_ - _ : Int)) := Int.reduceSub
/-- The product of two integer literals, Lean's `Int.reduceMul`. -/
dsimproc [wp_expr_simp] wpReduceMul ((_ * _ : Int)) := Int.reduceMul
/-- The order `≤` of two integer literals, decided: Lean's `Int.reduceLE`. -/
simproc [wp_expr_simp] wpReduceLE (((_ : Int) ≤ _)) := Int.reduceLE
/-- The order `<` of two integer literals, decided: Lean's `Int.reduceLT`. -/
simproc [wp_expr_simp] wpReduceLT (((_ : Int) < _)) := Int.reduceLT
/-- The equality of two integer literals, decided: Lean's `Int.reduceEq`. -/
simproc [wp_expr_simp] wpReduceEq (((_ : Int) = _)) := Int.reduceEq
/-- The disequality of two integer literals, decided: Lean's `Int.reduceNe`. -/
simproc [wp_expr_simp] wpReduceNe (((_ : Int) ≠ _)) := Int.reduceNe
/-- The equality of two string literals, decided: Lean's `String.reduceEq`. -/
simproc [wp_expr_simp] wpReduceStringEq (((_ : String) = _)) := String.reduceEq
/-- The equality of two applications of distinct constructors, false: Lean's `reduceCtorEq`. -/
simproc [wp_expr_simp] wpReduceCtorEq ((_ = _)) := reduceCtorEq

/-! The test of a comparison that is not of literals, decided from the context. -/

open Lean Meta Elab.Tactic.Omega in
/-- The test `decide p` of a comparison of integers that is not of literals, as
`((k + 1 : Nat) : Int) = 0`: `true` or `false` when `omega` proves `p` or `¬ p` from the context. -/
simproc [wp_expr_simp] wpDecideOmega (decide _) := fun e => do
  let_expr Decidable.decide p inst := e | return .continue
  let comparison := match_expr p with
    | Eq α _ _ => α.isConstOf ``Int
    | LE.le α _ _ _ => α.isConstOf ``Int
    | LT.lt α _ _ _ => α.isConstOf ``Int
    | _ => false
  unless comparison && !p.hasMVar do return .continue
  let byOmega (q : Expr) : MetaM (Option Expr) := observing? do
    let g ← mkFreshExprMVar q
    let some g' ← g.mvarId!.falseOrByContra | failure
    g'.withContext do omega (← getLocalHyps).toList g'
    mkAuxTheorem q (← instantiateMVars g) (zetaDelta := true)
  if let some h ← byOmega p then
    return .done { expr := mkConst ``true, proof? := mkApp3 (mkConst ``decide_eq_true) p inst h }
  if let some h ← byOmega (mkNot p) then
    return .done { expr := mkConst ``false, proof? := mkApp3 (mkConst ``decide_eq_false) p inst h }
  return .continue

theorem tac_wp_expr_eq {PROP : Type _} [BI PROP] {Δ : PROP} (W : Exp → PROP) {e e' : Exp}
    (heq : e = e') (h : Δ ⊢ W e') : Δ ⊢ W e :=
  heq ▸ h

theorem entails_wand_sep_of_split {PROP : Type _} [BI PROP] [BIAffine PROP] {Δ Δ' P : PROP}
    {p : Bool} (h : Δ ⊣⊢ Δ' ∗ □?p P) :
    Δ ⊢ (P -∗ Δ) ∗ P := by
  cases p with
  | false => exact h.1.trans (sep_mono_left (wand_intro h.2))
  | true =>
    exact h.1.trans <| (sep_mono_right intuitionistically_sep_idem.2).trans <| sep_assoc.2.trans <|
      sep_mono (wand_intro (sep_elim_left.trans h.2)) intuitionistically_elim

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {E : NSet Name} {Φ : Val → iProp B GF} {Δ Δ' : iProp B GF}

/-! ## Pure steps -/

/-- A binary operation as a pure step whose result is computed: HeapLang's own instance leaves the
result an unconstrained output, which instance search cannot return. -/
instance (priority := high) pureExec_binop {op : BinOp} {v₁ v₂ : Val} :
    PureExec ((BinOp.eval op v₁ v₂).isSome) 1 (Exp.binop op (ofVal v₁) (ofVal v₂))
      (ofVal ((BinOp.eval op v₁ v₂).getD v₁)) where
  pureExec h := by
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h
    have := (HeapLang.instPureExecBinOp (op := op) (v1 := v₁) (v2 := v₂) (v' := v')).pureExec hv'
    simpa [hv'] using this

/-- The lemma of the tactic `pure_step`, whose `e'` is the reduct simplified. -/
theorem tac_pure_step (K : List ECtxItem) {e₁ e₂ e' : Exp} {φ : Prop} (hp : PureExec φ 1 e₁ e₂)
    (hφ : φ) (heq : fill K e₂ = e') : fill K e₁ -ᵖ-> e' := by
  subst heq
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  exact PureExec.one_step (hp := Language.pureExec_fill (fill (Expr := Exp) K) hp) hφ

theorem pure_step_app2 {fv v₁ v₂ : Val} {f x : Binder} {body : Exp} (hf : fv = .rec_ f x body) :
    Exp.app (Exp.app (ofVal fv) (ofVal v₁)) (ofVal v₂) -ᵖ->
      Exp.app ((body.subst f fv).subst x v₁) (ofVal v₂) := by
  subst hf
  haveI := EctxLanguage.instContextFill (Expr := Exp) [.appL v₂]
  exact PureExec.one_step (hp := Language.pureExec_fill (fill (Expr := Exp) [.appL v₂])
    HeapLang.instPureExecBeta) trivial

/-! ## The lemmas of `gwp` -/

section gwpTac

variable {r g : Conf B GF Exp Val → iProp B GF} (K : List ECtxItem)

theorem tac_gwp_bind {e : Exp}
    (h : Δ ⊢ gwp β d J r g E e (fun v => gwp β d J r g E (fill K (ofVal v : Exp)) Φ)) :
    Δ ⊢ gwp β d J r g E (fill K e) Φ :=
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  h.trans (gwp_bind (fill (Expr := Exp) K))

/-- Bind of an expression that is not a value: its step gives the continuation the hypotheses
`g g` (`gwp_bind_guarded`). -/
theorem tac_gwp_bind_guarded {e : Exp} (he : toVal e = none)
    (h : Δ ⊢ gwp β d J ⊥ g E e (fun v => gwp β d J g g E (fill K (ofVal v : Exp)) Φ)) :
    Δ ⊢ gwp β d J r g E (fill K e) Φ := by
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  refine h.trans (Entails.trans ?_ (gwp_bind_guarded
    (Ψ := fun v => gwp β d J g g E (fill K (ofVal v : Exp)) Φ) (fill (Expr := Exp) K) he))
  iintro H
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iexact Hv

/-- A pure step, after which the guarded hypothesis is usable (`gwp_pure_steps`). -/
theorem tac_gwp_pure {e₁ e₂ : Exp} {φ : Prop} {n : Nat} (hp : PureExec φ (n + 1) e₁ e₂)
    (hφ : φ) (h : Δ ⊢ gwp β d J g g E (fill K e₂) Φ) :
    Δ ⊢ gwp β d J r g E (fill K e₁) Φ :=
  h.trans (gwp_pure_steps ((EctxLanguage.pureExec_fill _ _ hp).pureExec hφ))

/-- The goal at the hypotheses `⊥ g`, where a rule stated for `pwp` applies (`gwp_of_pwp`). -/
theorem tac_gwp_of_pwp {e : Exp} (h : Δ ⊢ pwp β d J g E e Φ) : Δ ⊢ gwp β d J r g E e Φ :=
  h.trans gwp_of_pwp

theorem tac_gwp_of_pwp_bot {e : Exp} (h : Δ ⊢ pwp β d J ⊥ E e Φ) :
    Δ ⊢ gwp β d J r g E e Φ :=
  h.trans gwp_of_pwp_bot

theorem tac_gwp_value {v : Val} (h : Δ ⊢ fupd β d E E (Φ v)) :
    Δ ⊢ gwp β d J r g E (ofVal v : Exp) Φ :=
  h.trans gwp_value_fupd

/-- At a value, the postcondition, when the goal eliminates a masked update itself. -/
theorem tac_gwp_value_nofupd {v : Val} (h : Δ ⊢ Φ v) :
    Δ ⊢ gwp β d J r g E (ofVal v : Exp) Φ :=
  h.trans gwp_value

/-- The step of an atomic `e` by its law `P -∗ (Q -∗ Ψ w) -∗ …`: the context gives `P`, its rest
with `Q` the continuation, at the hypotheses `g g`. -/
theorem tac_gwp_atomic {e : Exp} (he : toVal e = none) {P Q : iProp B GF} {w : Val}
    (hlaw : ∀ Ψ : Val → iProp B GF, ⊢ P -∗ (Q -∗ Ψ w) -∗ gwp β d J ⊥ g E e Ψ)
    (hsplit : Δ ⊣⊢ Δ' ∗ P)
    (hcont : Δ' ∗ Q ⊢ gwp β d J g g E (fill K (ofVal w : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K e) Φ := by
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  refine hsplit.1.trans (Entails.trans ?_
    (gwp_bind_guarded (Ψ := fun v => iprop(⌜v = w⌝ ∗ Q)) (fill (Expr := Exp) K) he))
  iintro ⟨HΔ, HP⟩
  isplitl [HP]
  · iapply hlaw $$ HP
    iintro HQ
    iframe HQ
    ipureintro
    rfl
  · iintro %v ⟨%hv, HQ⟩
    subst hv
    iapply hcont
    iframe

/-- The step of an atomic `e` by a law that reads `P` and gives it back: `P` is in either context,
which the continuation keeps as it is. -/
theorem tac_gwp_read {e : Exp} (he : toVal e = none) {p : Bool} {P : iProp B GF} {w : Val}
    (hlaw : ∀ Ψ : Val → iProp B GF, ⊢ P -∗ (P -∗ Ψ w) -∗ gwp β d J ⊥ g E e Ψ)
    (hsplit : Δ ⊣⊢ Δ' ∗ □?p P) (hcont : Δ ⊢ gwp β d J g g E (fill K (ofVal w : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K e) Φ :=
  (entails_wand_sep_of_split hsplit).trans
    (tac_gwp_atomic K he hlaw .rfl (wand_elim_left.trans hcont))

theorem tac_gwp_alloc {v : Val}
    (hcont : ∀ l : Loc,
      Δ ∗ l ↦ v ⊢ gwp β d J g g E (fill K (ofVal hl_val(#l) : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(ref(v(&v)))) Φ := by
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  refine Entails.trans ?_ (gwp_bind_guarded
    (Ψ := fun w => iprop(∃ l : Loc, ⌜w = hl_val(#l)⌝ ∗ l ↦ v)) (fill (Expr := Exp) K) rfl)
  iintro HΔ
  isplitl []
  · iapply gwp_alloc
    iintro %l Hl
    iexists l
    iframe Hl
    ipureintro
    rfl
  · iintro %w ⟨%l, %hw, Hl⟩
    subst hw
    iapply hcont l
    iframe

theorem tac_gwp_cmpXchg {l : Loc} {v v₁ v₂ : Val} (hsafe : v.compareSafe v₁)
    (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hsuc : v = v₁ →
      Δ' ∗ l ↦ v₂ ⊢ gwp β d J g g E (fill K (ofVal hl_val((&v, #true)) : Exp)) Φ)
    (hfail : v ≠ v₁ →
      Δ' ∗ l ↦ v ⊢ gwp β d J g g E (fill K (ofVal hl_val((&v, #false)) : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(cmpXchg(#l, v(&v₁), v(&v₂)))) Φ :=
  if heq : v = v₁ then
    tac_gwp_atomic K rfl (fun _ => gwp_cmpXchg_suc heq hsafe) hsplit (hsuc heq)
  else
    tac_gwp_atomic K rfl (fun _ => gwp_cmpXchg_fail heq hsafe) hsplit (hfail heq)

/-- The law that `wp_fork` applies: the forked thread at the hypotheses `g g`. -/
theorem gwp_fork_guarded {e : Exp} :
    ⊢ gwp β d J g g ⊤ e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗
      gwp β d J r g E hl(fork(&e)) Φ :=
  haveI := EctxLanguage.instContextFill (Expr := Exp) []
  (gwp_fork_ctx (r := r) (E := E) (Φ := Φ) (fill (Expr := Exp) [])).trans
    (wand_mono .rfl (wand_mono gwp_value .rfl))

end gwpTac

/-! ## The lemmas of `twp` -/

section twpTac

variable (K : List ECtxItem)

theorem tac_twp_bind {e : Exp}
    (h : Δ ⊢ twp β d E e (fun v => twp β d E (fill K (ofVal v : Exp)) Φ)) :
    Δ ⊢ twp β d E (fill K e) Φ :=
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  h.trans (twp_bind (fill (Expr := Exp) K))

theorem tac_twp_pure {e₁ e₂ : Exp} {φ : Prop} {n : Nat} (hp : PureExec φ n e₁ e₂) (hφ : φ)
    (h : Δ ⊢ twp β d E (fill K e₂) Φ) : Δ ⊢ twp β d E (fill K e₁) Φ :=
  h.trans (wpPre_fold_pure_steps (fun a => (twp_unfold a).2)
    ((EctxLanguage.pureExec_fill _ _ hp).pureExec hφ))

theorem tac_twp_value {v : Val} (h : Δ ⊢ fupd β d E E (Φ v)) :
    Δ ⊢ twp β d E (ofVal v : Exp) Φ :=
  h.trans twp_value_fupd.2

theorem tac_twp_value_nofupd {v : Val} (h : Δ ⊢ Φ v) : Δ ⊢ twp β d E (ofVal v : Exp) Φ :=
  h.trans twp_value

theorem tac_twp_atomic {e : Exp} {P Q : iProp B GF} {w : Val}
    (hlaw : ∀ Ψ : Val → iProp B GF, ⊢ P -∗ (Q -∗ Ψ w) -∗ twp β d E e Ψ)
    (hsplit : Δ ⊣⊢ Δ' ∗ P) (hcont : Δ' ∗ Q ⊢ twp β d E (fill K (ofVal w : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K e) Φ := by
  refine hsplit.1.trans (Entails.trans ?_ (tac_twp_bind K .rfl))
  iintro ⟨HΔ, HP⟩
  iapply hlaw $$ HP
  iintro HQ
  iapply hcont
  iframe

theorem tac_twp_read {p : Bool} {e : Exp} {P : iProp B GF} {w : Val}
    (hlaw : ∀ Ψ : Val → iProp B GF, ⊢ P -∗ (P -∗ Ψ w) -∗ twp β d E e Ψ)
    (hsplit : Δ ⊣⊢ Δ' ∗ □?p P) (hcont : Δ ⊢ twp β d E (fill K (ofVal w : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K e) Φ :=
  (entails_wand_sep_of_split hsplit).trans (tac_twp_atomic K hlaw .rfl (wand_elim_left.trans hcont))

theorem tac_twp_alloc {v : Val}
    (hcont : ∀ l : Loc,
      Δ ∗ l ↦ v ⊢ twp β d E (fill K (ofVal hl_val(#l) : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(ref(v(&v)))) Φ := by
  refine Entails.trans ?_ (tac_twp_bind K .rfl)
  iintro HΔ
  iapply twp_alloc
  iintro %l Hl
  iapply hcont l
  iframe

theorem tac_twp_cmpXchg {l : Loc} {v v₁ v₂ : Val} (hsafe : v.compareSafe v₁)
    (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hsuc : v = v₁ → Δ' ∗ l ↦ v₂ ⊢ twp β d E (fill K (ofVal hl_val((&v, #true)) : Exp)) Φ)
    (hfail : v ≠ v₁ →
      Δ' ∗ l ↦ v ⊢ twp β d E (fill K (ofVal hl_val((&v, #false)) : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(cmpXchg(#l, v(&v₁), v(&v₂)))) Φ :=
  if heq : v = v₁ then
    tac_twp_atomic K (fun _ => twp_cmpXchg_suc heq hsafe) hsplit (hsuc heq)
  else
    tac_twp_atomic K (fun _ => twp_cmpXchg_fail heq hsafe) hsplit (hfail heq)

end twpTac

/-! ## Arrays: the offset of a location, the allocation of `n` locations

The simp set evaluates the offset `l +ₗ i` to the location `l + i`, at which the laws of an array
apply. -/

namespace HeapLangSimp

@[wp_expr_simp] theorem getD_eval_offset {l : Loc} {i : Int} {v : Val} :
    (BinOp.eval .offset (.lit (.loc l)) (.lit (.int i))).getD v = .lit (.loc (l + i)) := by
  rw [HeapLang.BinOp.eval_lit_loc _ _ _ (by decide)]
  rfl

end HeapLangSimp

section allocNTac

variable (K : List ECtxItem) {n : Int} {v : Val}

theorem tac_gwp_allocN {r g : Conf B GF Exp Val → iProp B GF} (hn : 0 < n)
    (hcont : ∀ l : Loc,
      Δ ∗ l ↦∗ List.replicate n.toNat v ⊢ gwp β d J g g E (fill K (ofVal hl_val(#l) : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(allocn(#n, v(&v)))) Φ := by
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  refine Entails.trans ?_ (gwp_bind_guarded
    (Ψ := fun w => iprop(∃ l : Loc, ⌜w = hl_val(#l)⌝ ∗ l ↦∗ List.replicate n.toNat v))
    (fill (Expr := Exp) K) rfl)
  iintro HΔ
  isplitl []
  · iapply gwp_allocN hn
    iintro %l Hl
    iexists l
    iframe Hl
    ipureintro
    rfl
  · iintro %w ⟨%l, %hw, Hl⟩
    subst hw
    iapply hcont l
    iframe

theorem tac_twp_allocN (hn : 0 < n)
    (hcont : ∀ l : Loc,
      Δ ∗ l ↦∗ List.replicate n.toNat v ⊢ twp β d E (fill K (ofVal hl_val(#l) : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(allocn(#n, v(&v)))) Φ := by
  refine Entails.trans ?_ (tac_twp_bind K .rfl)
  iintro HΔ
  iapply twp_allocN hn
  iintro %l Hl
  iapply hcont l
  iframe

end allocNTac

end NoStepIndex

end
