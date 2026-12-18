module

public import NoStepIndex.HeapLang.Total
public import Iris.HeapLang.Tactic

/-! # HeapLang: the lemmas of the tactics

The lemmas by which the tactics of `HeapLang/Tactics.lean` prove a goal
`Δ ⊢ gwp β d J r g E e Φ` or `Δ ⊢ twp β d E e Φ` (Iris-Lean's `tac_wp_*`), with the expression
split as `fill K e₁` at the evaluation context `K` that the tactic finds, and the normalisation
of the expressions (the simp set `wp_expr_simp`, Iris-Lean's). Each lemma is a rule of
`HeapLang/Laws.lean`, `HeapLang/Total.lean` or `ProgramLogic/WeakestPre/` at the context `fill K`
(`EctxLanguage.instContextFill`).

At the hypotheses `r g` of `gwp`, a step of the program, pure or atomic, ends at the hypotheses
`g g` (`gwp_pure_steps`, `gwp_bind_guarded`): after it the guarded coinduction hypothesis is usable
at once, as the step strips the later from Iris's Löb hypothesis. Bind keeps the hypotheses. A
`twp` goal stays one. A law `⊢ P -∗ (Q -∗ Φ w) -∗ gwp … e Φ` of an atomic expression `e` takes the
resource `P` from the context and leaves `Q` beside the rest (`tac_gwp_atomic`,
`tac_twp_atomic`).

## Main statements
`tac_gwp_bind`, `tac_gwp_pure`, `tac_gwp_of_pwp`, `tac_gwp_value`, `tac_gwp_atomic`,
`tac_gwp_load`, `tac_gwp_alloc`, `tac_gwp_cmpXchg`, `tac_twp_bind`, `tac_twp_pure`,
`tac_twp_value`, `tac_twp_atomic`, `tac_twp_load`, `tac_twp_alloc`, `tac_twp_cmpXchg` -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp Binder)
open ToVal (ofVal)
open scoped HeapLangNotation
open Ordinals (Ordinal)

/-! ## The simp set of the expressions

After a β-step the expression contains substitutions, and after a binary operation an evaluation;
the rules are stated with `ofVal`, the form the notation `hl(...)` produces. They are those of
Iris-Lean's simp set `wp_expr_simp` (`Iris/HeapLang/ProofMode.lean`, which is not imported because
it loads Iris-Lean's step-indexed weakest precondition), with the evaluation of the binary
operations on integer literals and on a counter `k + 1`. -/

namespace HeapLangSimp

variable {x : String} {v v' : Val} {e e₀ e₁ e₂ : Exp}

@[wp_expr_simp] theorem subst_anon : Exp.subst .anon v e = e := rfl
@[wp_expr_simp] theorem subst_ofVal : Exp.subst (.named x) v (ofVal v') = ofVal v' := rfl
@[wp_expr_simp] theorem subst_var_eq : Exp.subst (.named x) v (.var x) = ofVal v := by
  simp [Exp.subst, Exp.substStr]
@[wp_expr_simp] theorem subst_var_ne {y : String} (h : x ≠ y) :
    Exp.subst (.named x) v (.var y) = .var y := by
  simp [Exp.subst, Exp.substStr, h]
@[wp_expr_simp] theorem subst_rec_eq {f y : Binder}
    (h : Binder.named x = f ∨ Binder.named x = y) :
    Exp.subst (.named x) v (.rec_ f y e) = .rec_ f y e := by
  simp only [Exp.subst, Exp.substStr]; split <;> grind
@[wp_expr_simp] theorem subst_rec_ne {f y : Binder} (h₁ : Binder.named x ≠ f)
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

@[wp_expr_simp] theorem getD_eval_int {op : BinOp} {n₁ n₂ : Int} {v : Val} :
    (BinOp.eval op (.lit (.int n₁)) (.lit (.int n₂))).getD v =
      ((Val.lit <$> op.evalInt n₁ n₂).getD v) := by
  rw [HeapLang.BinOp.eval_lit_int]

/-! The test and the decrement of a counter `k + 1`. -/

@[wp_expr_simp] theorem decide_natCast_succ_eq_zero (k : Nat) :
    decide (((k + 1 : Nat) : Int) = 0) = false :=
  decide_eq_false (by omega)
@[wp_expr_simp] theorem natCast_succ_sub_one (k : Nat) : ((k + 1 : Nat) : Int) - 1 = k := by
  omega

end HeapLangSimp

attribute [wp_expr_simp] HeapLang.BinOp.evalInt Option.map_some Option.getD_some
  Option.map_eq_map _root_.decide_true _root_.decide_false _root_.ne_eq _root_.not_false_eq_true
  _root_.not_true_eq_false HeapLang.Binder.named.injEq _root_.or_true _root_.true_or
  _root_.or_false _root_.false_or Int.natCast_zero _root_.eq_self_iff_true

/-! The evaluations on literals, as simprocs of the set. -/

dsimproc [wp_expr_simp] reduceAdd_wp ((_ + _ : Int)) := Int.reduceAdd
dsimproc [wp_expr_simp] reduceSub_wp ((_ - _ : Int)) := Int.reduceSub
dsimproc [wp_expr_simp] reduceMul_wp ((_ * _ : Int)) := Int.reduceMul
simproc [wp_expr_simp] reduceLE_wp (((_ : Int) ≤ _)) := Int.reduceLE
simproc [wp_expr_simp] reduceLT_wp (((_ : Int) < _)) := Int.reduceLT
simproc [wp_expr_simp] reduceEq_wp (((_ : Int) = _)) := Int.reduceEq
simproc [wp_expr_simp] reduceNe_wp (((_ : Int) ≠ _)) := Int.reduceNe
simproc [wp_expr_simp] reduceStringEq_wp (((_ : String) = _)) := String.reduceEq
simproc [wp_expr_simp] reduceCtorEq_wp ((_ = _)) := reduceCtorEq

/-- A rewriting of the expression of a goal, of any weakest precondition `W`. -/
theorem tac_wp_expr_eq {PROP : Type _} [BI PROP] {Δ : PROP} (W : Exp → PROP) {e e' : Exp}
    (heq : e = e') (h : Δ ⊢ W e') : Δ ⊢ W e :=
  heq ▸ h

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapIn Loc (Option Val) B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {E : NSet Name} {Φ : Val → iProp B GF} {Δ Δ' : iProp B GF}

/-! ## The lemmas of `gwp` -/

section gwpTac

variable {r g : Conf B GF Exp Val → iProp B GF} (K : List ECtxItem)

/-- Bind at the evaluation context `K`, at the hypotheses of the goal (`gwp_bind`). -/
theorem tac_gwp_bind {e : Exp}
    (h : Δ ⊢ gwp β d J r g E e (fun v => gwp β d J r g E (fill K (ofVal v : Exp)) Φ)) :
    Δ ⊢ gwp β d J r g E (fill K e) Φ :=
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  h.trans (gwp_bind (fill (Expr := Exp) K))

/-- A pure step at the evaluation context `K`, after which the guarded hypothesis is usable at
once (`gwp_pure_steps`). -/
theorem tac_gwp_pure {e₁ e₂ : Exp} {φ : Prop} {n : Nat} (hp : PureExec φ (n + 1) e₁ e₂)
    (hφ : φ) (h : Δ ⊢ gwp β d J g g E (fill K e₂) Φ) :
    Δ ⊢ gwp β d J r g E (fill K e₁) Φ :=
  h.trans (gwp_pure_steps ((EctxLanguage.pureExec_fill _ _ hp).pureExec hφ))

/-- The goal at the hypotheses `⊥ g`, the `pwp` of `g` (`gwp_of_pwp`): a rule stated for `pwp`
applies there. -/
theorem tac_gwp_of_pwp {e : Exp} (h : Δ ⊢ pwp β d J g E e Φ) : Δ ⊢ gwp β d J r g E e Φ :=
  h.trans gwp_of_pwp

/-- The goal at the hypotheses `⊥ ⊥`, the `pwp` of `⊥` (`gwp_of_pwp_bot`). -/
theorem tac_gwp_of_pwp_bot {e : Exp} (h : Δ ⊢ pwp β d J ⊥ E e Φ) :
    Δ ⊢ gwp β d J r g E e Φ :=
  h.trans gwp_of_pwp_bot

/-- At a value, the postcondition after a masked update (`gwp_value_fupd`). -/
theorem tac_gwp_value {v : Val} (h : Δ ⊢ fupd β d E E (Φ v)) :
    Δ ⊢ gwp β d J r g E (ofVal v : Exp) Φ :=
  h.trans gwp_value_fupd

/-- At a value, the postcondition, when the goal eliminates a masked update itself. -/
theorem tac_gwp_value_nofupd {v : Val} (h : Δ ⊢ Φ v) :
    Δ ⊢ gwp β d J r g E (ofVal v : Exp) Φ :=
  h.trans gwp_value

/-- The step of an atomic expression `e` at the evaluation context `K`, by its law with
precondition `P`, resource `Q` and result `w`: the context gives `P`, and its rest with `Q` gives
the continuation, after which the guarded hypothesis is usable at once (`gwp_bind_guarded`). -/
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

/-! The laws of `HeapLang/Laws.lean` at the evaluation context `K`. -/

theorem tac_gwp_load {l : Loc} {q : Qp} {v : Val} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦{q} v)
    (hcont : Δ' ∗ l ↦{q} v ⊢ gwp β d J g g E (fill K (ofVal v : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(!#l)) Φ :=
  tac_gwp_atomic K rfl (fun _ => gwp_load) hsplit hcont

theorem tac_gwp_store {l : Loc} {v v' : Val} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hcont : Δ' ∗ l ↦ v' ⊢ gwp β d J g g E (fill K (ofVal hl_val(#()) : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(#l ← v(&v'))) Φ :=
  tac_gwp_atomic K rfl (fun _ => gwp_store) hsplit hcont

theorem tac_gwp_free {l : Loc} {v : Val} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hcont : Δ' ∗ pointsTo l none ⊢ gwp β d J g g E (fill K (ofVal hl_val(#()) : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(free(#l))) Φ :=
  tac_gwp_atomic K rfl (fun _ => gwp_free) hsplit hcont

theorem tac_gwp_xchg {l : Loc} {v v' : Val} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hcont : Δ' ∗ l ↦ v' ⊢ gwp β d J g g E (fill K (ofVal v : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(xchg(#l, v(&v')))) Φ :=
  tac_gwp_atomic K rfl (fun _ => gwp_xchg) hsplit hcont

theorem tac_gwp_faa {l : Loc} {i₁ i₂ : Int} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ hl_val(#i₁))
    (hcont : Δ' ∗ l ↦ hl_val(#(i₁ + i₂)) ⊢
      gwp β d J g g E (fill K (ofVal hl_val(#i₁) : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(faa(#l, #i₂))) Φ :=
  tac_gwp_atomic K rfl (fun _ => gwp_faa) hsplit hcont

theorem tac_gwp_cmpXchg_suc {l : Loc} {v v₁ v₂ : Val} (heq : v = v₁)
    (hsafe : v.compareSafe v₁) (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hcont : Δ' ∗ l ↦ v₂ ⊢ gwp β d J g g E (fill K (ofVal hl_val((&v, #true)) : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(cmpXchg(#l, v(&v₁), v(&v₂)))) Φ :=
  tac_gwp_atomic K rfl (fun _ => gwp_cmpXchg_suc heq hsafe) hsplit hcont

theorem tac_gwp_cmpXchg_fail {l : Loc} {q : Qp} {v v₁ v₂ : Val} (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) (hsplit : Δ ⊣⊢ Δ' ∗ l ↦{q} v)
    (hcont : Δ' ∗ l ↦{q} v ⊢
      gwp β d J g g E (fill K (ofVal hl_val((&v, #false)) : Exp)) Φ) :
    Δ ⊢ gwp β d J r g E (fill K hl(cmpXchg(#l, v(&v₁), v(&v₂)))) Φ :=
  tac_gwp_atomic K rfl (fun _ => gwp_cmpXchg_fail hne hsafe) hsplit hcont

/-- The allocation at the evaluation context `K`: the new location is introduced with its
points-to (`gwp_alloc`). -/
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

/-- `cmpXchg` at the evaluation context `K`, by cases on the comparison: the success leaves the
new value, the failure the points-to as it is. -/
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

end gwpTac

/-! ## The lemmas of `twp` -/

section twpTac

variable (K : List ECtxItem)

/-- Bind at the evaluation context `K` (`twp_bind`). -/
theorem tac_twp_bind {e : Exp}
    (h : Δ ⊢ twp β d E e (fun v => twp β d E (fill K (ofVal v : Exp)) Φ)) :
    Δ ⊢ twp β d E (fill K e) Φ :=
  haveI := EctxLanguage.instContextFill (Expr := Exp) K
  h.trans (twp_bind (fill (Expr := Exp) K))

/-- A pure step at the evaluation context `K`. -/
theorem tac_twp_pure {e₁ e₂ : Exp} {φ : Prop} {n : Nat} (hp : PureExec φ n e₁ e₂) (hφ : φ)
    (h : Δ ⊢ twp β d E (fill K e₂) Φ) : Δ ⊢ twp β d E (fill K e₁) Φ :=
  h.trans (wpPre_fold_pure_steps (fun a => (twp_unfold a).2)
    ((EctxLanguage.pureExec_fill _ _ hp).pureExec hφ))

/-- At a value, the postcondition after a masked update (`twp_value_fupd`). -/
theorem tac_twp_value {v : Val} (h : Δ ⊢ fupd β d E E (Φ v)) :
    Δ ⊢ twp β d E (ofVal v : Exp) Φ :=
  h.trans twp_value_fupd.2

/-- At a value, the postcondition, when the goal eliminates a masked update itself. -/
theorem tac_twp_value_nofupd {v : Val} (h : Δ ⊢ Φ v) : Δ ⊢ twp β d E (ofVal v : Exp) Φ :=
  h.trans twp_value

/-- The step of an atomic expression `e` at the evaluation context `K`, by its law with
precondition `P`, resource `Q` and result `w`. -/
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

/-! The laws of `HeapLang/Total.lean` at the evaluation context `K`. -/

theorem tac_twp_load {l : Loc} {q : Qp} {v : Val} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦{q} v)
    (hcont : Δ' ∗ l ↦{q} v ⊢ twp β d E (fill K (ofVal v : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(!#l)) Φ :=
  tac_twp_atomic K (fun _ => twp_load) hsplit hcont

theorem tac_twp_store {l : Loc} {v v' : Val} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hcont : Δ' ∗ l ↦ v' ⊢ twp β d E (fill K (ofVal hl_val(#()) : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(#l ← v(&v'))) Φ :=
  tac_twp_atomic K (fun _ => twp_store) hsplit hcont

theorem tac_twp_free {l : Loc} {v : Val} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hcont : Δ' ∗ pointsTo l none ⊢ twp β d E (fill K (ofVal hl_val(#()) : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(free(#l))) Φ :=
  tac_twp_atomic K (fun _ => twp_free) hsplit hcont

theorem tac_twp_xchg {l : Loc} {v v' : Val} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hcont : Δ' ∗ l ↦ v' ⊢ twp β d E (fill K (ofVal v : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(xchg(#l, v(&v')))) Φ :=
  tac_twp_atomic K (fun _ => twp_xchg) hsplit hcont

theorem tac_twp_faa {l : Loc} {i₁ i₂ : Int} (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ hl_val(#i₁))
    (hcont : Δ' ∗ l ↦ hl_val(#(i₁ + i₂)) ⊢ twp β d E (fill K (ofVal hl_val(#i₁) : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(faa(#l, #i₂))) Φ :=
  tac_twp_atomic K (fun _ => twp_faa) hsplit hcont

theorem tac_twp_cmpXchg_suc {l : Loc} {v v₁ v₂ : Val} (heq : v = v₁)
    (hsafe : v.compareSafe v₁) (hsplit : Δ ⊣⊢ Δ' ∗ l ↦ v)
    (hcont : Δ' ∗ l ↦ v₂ ⊢ twp β d E (fill K (ofVal hl_val((&v, #true)) : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(cmpXchg(#l, v(&v₁), v(&v₂)))) Φ :=
  tac_twp_atomic K (fun _ => twp_cmpXchg_suc heq hsafe) hsplit hcont

theorem tac_twp_cmpXchg_fail {l : Loc} {q : Qp} {v v₁ v₂ : Val} (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) (hsplit : Δ ⊣⊢ Δ' ∗ l ↦{q} v)
    (hcont : Δ' ∗ l ↦{q} v ⊢ twp β d E (fill K (ofVal hl_val((&v, #false)) : Exp)) Φ) :
    Δ ⊢ twp β d E (fill K hl(cmpXchg(#l, v(&v₁), v(&v₂)))) Φ :=
  tac_twp_atomic K (fun _ => twp_cmpXchg_fail hne hsafe) hsplit hcont

/-- The allocation at the evaluation context `K` (`twp_alloc`). -/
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

/-- `cmpXchg` at the evaluation context `K`, by cases on the comparison. -/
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

end NoStepIndex

end
