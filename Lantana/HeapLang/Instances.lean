/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Iris-Lean's `Iris.HeapLang.Instances`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Sergei Stepanenko, Markus de Medeiros
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Lantana.HeapLang.Syntax
public import Lantana.HeapLang.Notation
public import Lantana.HeapLang.Semantics
public import Lantana.ProgramLogic.Language
public import Std.Data.ExtTreeMap
public import Iris.Std.FromMathlib

/-! # HeapLang: the language instance and its class instances

HeapLang as an Iris-Lean `EctxItemLanguage` (`instEctxItemLanguageExp`), with no events, and its
`PureExec` and `Atomic` instances, as in Iris-Lean's `Iris.HeapLang.Instances`: without the
prophecy steps, with the steps of `label` and `chooseNat`, and with the atomicity of every other
redex whose step ends in a value. Lantana adds that no thread is crashed (`instCrash`), the
`IntoVal` and `AsVal` instances of values, and the fold of a thread's expression
(`threadExprSat_iff`).
See `docs/program-logic.md`, §4.

## Main statements
`instEctxItemLanguageExp`, `instCrash`, `threadExprSat_iff` -/

@[expose] public section
namespace Lantana.HeapLang

open Iris
open ProgramLogic ProgramLogic.Language FromMathlib EctxItemLanguage EctxLanguage

/-- HeapLang as a language with evaluation context items: the base step is `BaseStep`, with no
event. -/
instance instEctxItemLanguageExp : EctxItemLanguage Exp ECtxItem State Empty Val where
  baseStep := fun ⟨e, σ⟩ _ ⟨e', σ', eps⟩ => BaseStep e σ e' σ' eps
  fillItem := ECtxItem.fill
  fillItem_inj {Ki} e₁ e₂ h := by
    cases Ki <;> simp_all [ECtxItem.fill]
  fillItem_val e Ki h := by
    cases Ki <;> simp_all [ECtxItem.fill, toVal]
  -- `cases heq` tells the constructors apart and unifies the arguments: the same item, or a
  -- value on the other side (`cases hv1`/`cases hv2`); `simp_all` on the 729 pairs costs 6.5 s.
  fillItem_no_val_inj Ki₁ Ki₂ hv1 hv2 heq := by
    cases Ki₁ <;> cases Ki₂ <;> cases heq <;> first | rfl | cases hv1 | cases hv2
  val_stuck h := by cases h <;> rfl
  base_ctx_step_val {Ki} _ _ _ _ _ _ h := by
    cases Ki <;> cases h <;> rfl

@[simp]
theorem fillItem_expToVal_none (Ki : ECtxItem) (e : Exp) : toVal (fillItem Ki e) = none := by
  cases Ki <;> rfl

theorem fill_isSome_empty {K : List ECtxItem} {e : Exp}
    (h : (toVal (fill K e)).isSome) : K = [] := by
  cases K with
  | nil => rfl
  | cons Ki K' =>
    rw [fill_cons] at h
    have h2 := EctxLanguage.fill_val (K := K') (e := fillItem Ki e) h
    simp [fillItem_expToVal_none] at h2

theorem toVal_fill_some {K : List ECtxItem} {e : Exp} {v : Val}
    (h : toVal (fill K e) = some v) : K = [] ∧ e = Exp.ofVal v := by
  obtain rfl := fill_isSome_empty (K := K) (e := e) (by simp [h])
  exact ⟨rfl, (coe_of_toVal_eq_some (by simpa using h)).symm⟩

local macro "solve_subredex_values" : tactic =>
  `(tactic|
    (apply subredexes_are_values
     intro Ki e_inner heq
     cases Ki <;> cases heq <;> try rfl <;> try done))

local macro "solve_atomic" hstep:ident : tactic =>
  `(tactic| (cases baseStep_of_primStep $hstep (by solve_subredex_values)
             split
             · exact val_irreducible rfl _
             · rfl))

/-- A step emits no event: HeapLang's event type is empty. -/
theorem events_eq_nil : ∀ es : List Empty, es = []
  | [] => rfl
  | o :: _ => o.elim

theorem mk_pure_prim_step {e1 e2 : Exp} (hstep : ∀ σ, BaseStep e1 σ e2 σ [])
    (hpure : ∀ {σ1 e2' σ2 efs}, BaseStep e1 σ1 e2' σ2 efs → σ1 = σ2 ∧ e2 = e2' ∧ efs = [])
    (hsub : SubredexesAreValues e1) : PurePrimStep e1 e2 := by
  refine ⟨fun σ => ?_, fun Hstep => ?_⟩
  · exact ⟨e2, σ, [], BaseStep.ContextStep.intro (K := []) (hstep _)⟩
  · exact ⟨events_eq_nil _, hpure (baseStep_of_primStep Hstep hsub)⟩

instance instPureExecIfTrue {e1 e2 : Exp} : PureExec True 1 hl(if #true then &e1 else &e2) e1 where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

instance instPureExecIfFalse {e1 e2 : Exp} :
    PureExec True 1 hl(if #false then &e1 else &e2) e2 where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

instance instPureExecCaseInjl {v e1 e2} :
    PureExec True 1 (Exp.case hl(v(injl(&v))) e1 e2) (.app e1 (.ofVal v)) where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

instance instPureExecCaseInjr {v e1 e2} :
    PureExec True 1 (Exp.case hl(v(injr(&v))) e1 e2) (.app e2 (.ofVal v)) where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

instance instPureExecInjl {v : Val} : PureExec True 1 hl(injl(&v)) hl(v(injl(&v)))  where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

instance instPureExecInjr {v : Val} : PureExec True 1 hl(injr(&v)) hl(v(injr(&v)))  where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

instance instPureExecBeta {f x : Binder} {e : Exp} {v : Val} :
    PureExec True 1 hl(v(rec &f &x := &e) &v) ((e.subst f (.rec_ f x e)).subst x v) where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor; simp
    · cases hs; simp [*]
    · solve_subredex_values

instance instPureExecRec {f x e} :
    PureExec True 1 hl(rec &f &x := &e) hl(v(rec &f &x := &e)) where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp [*]
    · solve_subredex_values

instance instPureExecFst {v1 v2 : Val} : PureExec True 1 hl(fst(v((&v1, &v2)))) v1 where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp [*]
    · solve_subredex_values

instance instPureExecSnd {v1 v2 : Val} : PureExec True 1 hl(snd(v((&v1, &v2)))) v2 where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp [*]
    · solve_subredex_values

instance instPureExecPair {v1 v2 : Val} : PureExec True 1 hl((&v1, &v2)) hl(v((&v1, &v2)))  where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp [*]
    · solve_subredex_values

set_option synthInstance.checkSynthOrder false in
instance instPureExecUnOp {op : UnOp} {v v' : Val} :
    PureExec (op.eval v = some v') 1 (Exp.unop op (.ofVal v)) (.ofVal v') where
  pureExec h := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor; simp [*]
    · cases hs; simp_all [UnOp.eval]
    · solve_subredex_values

set_option synthInstance.checkSynthOrder false in
instance instPureExecBinOp {op : BinOp} {v1 v2 v' : Val} :
    PureExec (op.eval v1 v2 = some v') 1
      (Exp.binop op (.ofVal v1) (.ofVal v2)) (.ofVal v') where
  pureExec h := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor; simp [*]
    · cases hs; simp_all [BinOp.eval]
    · solve_subredex_values

-- higher priority than the generic binop instance
instance (priority := default + 10) instPureExecEqOp {v1 v2 : Val} :
    PureExec (v1.compareSafe v2) 1
      (Exp.binop .eq (.ofVal v1) (.ofVal v2)) (.ofVal (.lit (.bool (v1 == v2)))) where
  pureExec h := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor; simp [BinOp.eval, *]
    · cases hs; simp_all [BinOp.eval]
    · solve_subredex_values

instance instPureExecLabel {t : String} {v : Val} : PureExec True 1 hl(label(&t, &v)) v where
  pureExec _ := by
    refine .once <| mk_pure_prim_step (fun _ => ?_) (fun hs => ?_) ?_
    · constructor
    · cases hs; simp
    · solve_subredex_values

instance instAtomicLoad {s} {v : Val} : Atomic s hl(!&v) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicStore {s} {v1 v2 : Val} : Atomic s hl(&v1 ← &v2) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicFst {s} {v1 : Val} : Atomic s hl(fst(&v1)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicSnd {s} {v1 : Val} : Atomic s hl(snd(&v1)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicAllocN {s} {v1 v2 : Val} : Atomic s hl(allocn(&v1, &v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicFree {s} {v : Val} : Atomic s hl(free(&v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicXchg {s} {v1 v2 : Val} : Atomic s hl(xchg(&v1, &v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicFaa {s} {v1 v2 : Val} : Atomic s hl(faa(&v1, &v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicFork {s} {e : Exp} : Atomic s hl(fork(&e)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicChooseNat {s} : Atomic s hl(chooseNat()) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicCmpXChg {s} {v1 v2 v3 : Val} : Atomic s hl(cmpXchg(&v1, &v2, &v3)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicLabel {s} {t : String} {v : Val} : Atomic s hl(label(&t, &v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicRec {s} {f x : Binder} {e : Exp} : Atomic s hl(rec &f &x := &e) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicPair {s} {v1 v2 : Val} : Atomic s hl((&v1, &v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicInjl {s} {v : Val} : Atomic s hl(injl(&v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicInjr {s} {v : Val} : Atomic s hl(injr(&v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

/-- A function whose body is a value returns that value. -/
instance instAtomicBeta {s} {f x : Binder} {v1 v2 : Val} :
    Atomic s hl(v(rec &f &x := v(&v1)) &v2) where
  atomic {σ obs e' σ' eₜ} Hstep := by
    cases baseStep_of_primStep Hstep (by solve_subredex_values) with
    | betaS _ _ _ _ _ _ h =>
      subst h
      cases f <;> cases x <;> split <;> first | exact val_irreducible rfl _ | rfl

instance instAtomicUnOp {s} {op : UnOp} {v : Val} : Atomic s (Exp.unop op (.ofVal v)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicBinOp {s} {op : BinOp} {v1 v2 : Val} :
    Atomic s (Exp.binop op (.ofVal v1) (.ofVal v2)) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicIfTrue {s} {v1 : Val} {e2 : Exp} : Atomic s hl(if #true then &v1 else &e2) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

instance instAtomicIfFalse {s} {e1 : Exp} {v2 : Val} :
    Atomic s hl(if #false then &e1 else &v2) where
  atomic {σ obs e' σ' eₜ} Hstep := by solve_atomic Hstep

theorem primStep_val_baseStep {e : Exp} {σ : State} {obs : List Empty}
    {v : Val} {σ' : State} {efs : List Exp}
    (h : PrimStep.primStep (e, σ) obs (Exp.val v, σ', efs)) :
    BaseStep e σ (Exp.val v) σ' efs := by
  generalize hg : (Exp.val v : Exp) = g at h
  obtain ⟨Hbase⟩ := h
  rename_i a b K
  obtain rfl : K = [] := fill_isSome_empty (e := b) (by simp [← hg])
  simp only [EvContext.fill, List.foldl_nil] at hg ⊢
  subst hg
  exact Hbase

theorem base_step_to_val_always_to_val
    {e₁ : Exp} {σ₁ₐ : State} {v₂ₐ : Val} {σ₂ₐ : State}
    {efsₐ : List Exp} {σ₁ᵦ : State}
    {e₂ᵦ : Exp} {σ₂ᵦ : State} {efsᵦ : List Exp}
    (h₁ : BaseStep e₁ σ₁ₐ (Exp.val v₂ₐ) σ₂ₐ efsₐ)
    (h₂ : BaseStep e₁ σ₁ᵦ e₂ᵦ σ₂ᵦ efsᵦ) :
    (toVal e₂ᵦ).isSome := by
  cases h₁ <;> cases h₂ <;> simp_all; grind

theorem prim_step_to_val_always_to_val
    {e₁ : Exp} {σ₁ₐ : State} {κsₐ : List Empty} {v₂ₐ : Val} {σ₂ₐ : State}
    {efsₐ : List Exp} {σ₁ᵦ : State} {κsᵦ : List Empty}
    {e₂ᵦ : Exp} {σ₂ᵦ : State} {efsᵦ : List Exp}
    (h₁ : PrimStep.primStep (e₁, σ₁ₐ) κsₐ (Exp.val v₂ₐ, σ₂ₐ, efsₐ))
    (h₂ : PrimStep.primStep (e₁, σ₁ᵦ) κsᵦ (e₂ᵦ, σ₂ᵦ, efsᵦ)) :
    (toVal e₂ᵦ).isSome := by
  refine base_step_to_val_always_to_val (primStep_val_baseStep h₁) (baseStep_of_primStep h₂ ?_)
  intro K e' heq hnv
  rcases base_ctx_step_val (K := K) (e := e') (obs := [])
    (heq ▸ primStep_val_baseStep h₁) with h | h
  · rw [hnv] at h; simp at h
  · exact h

theorem base_step_to_val_atomic {e₁ : Exp} {σ₁ₐ : State} {v₂ₐ : Val}
    {σ₂ₐ : State} {efsₐ : List Exp} (a : Atomicity) (h : BaseStep e₁ σ₁ₐ (Exp.val v₂ₐ) σ₂ₐ efsₐ) :
    Atomic (State := State) a e₁ :=
  stronglyAtomic_atomic ⟨prim_step_to_val_always_to_val (primStep_of_baseStep (obs := []) h)⟩

/-! ## Lantana's additions -/

/-- No thread of HeapLang is ever crashed. -/
instance instCrash : Crash Exp State Empty Val where
  crashed _ _ := False
  crashed_not_val h := h.elim

theorem not_crashed (e : Exp) (σ : State) : ¬ Crash.crashed e σ := id

instance instIntoValVal (v : Val) : IntoVal (Exp.ofVal v : Exp) v := ⟨rfl⟩

instance instAsValVal (v : Val) : AsVal (Exp.ofVal v : Exp) := ⟨⟨v, rfl⟩⟩

theorem threadExprSat_iff {i : Nat} {C : List ECtxItem} {e : Exp} {σ : State} {tp : List Exp} :
    ThreadExprSat i C e σ tp ↔ tp[i]? = some (fill C e) :=
  .rfl

end HeapLang

end Lantana
