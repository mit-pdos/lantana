/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws

/-! # HeapLang: the lemmas of the tactics

The instance searches by which the tactics of `Lantana/HeapLang/Tactics.lean` find the pure
redex of an expression (`PureExecCtx`) and a subexpression in evaluation position (`InCtx`), and
the lemmas by which they prove a goal `glwp β d J r g i E e Φ` of thread `i`, with the token
`threadExpr i C e` of the thread. A pure step takes the bill `thCarriers i D` with one unit of
fuel of its obligations and ends at the hypotheses `g g` (`tac_lwp_step`); its general form, for
the steps that observe witnesses, leaves the payment as an existential (`tac_lwp_pure`). A bind
moves the context into the token (`tac_lwp_bind`), and at `r = ⊥` of an expression that is not a
value ends its continuation at `g g` (`tac_lwp_bind_guarded`). When the bound expression returns,
the token leaves the context of the bind again (`threadExpr_append_ofVal`).

## Main statements
`PureExecCtx`, `instPureExecUnOpEval`, `instPureExecBinOpEval`, `purePrimStep_of_pureExecCtx`,
`InCtx`, `tac_lwp_pure`, `tac_lwp_step`, `tac_lwp_bind`, `tac_lwp_bind_guarded`,
`threadExpr_append_ofVal`, `stepPre_nil` -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana.Model
open Iris.ProgramLogic (toVal fill EctxItemLanguage)
open Iris.ProgramLogic.Language (PureExec)
open Iris.ProgramLogic.ToVal (ofVal)
open Ordinals (Ordinal)

/-! ## The redex of an expression -/

/-- `e` reaches `e'` by `n` pure steps of its redex, under `φ`: the redex is found in the
evaluation context of `e` by instance search. -/
class PureExecCtx (φ : outParam Prop) (n : outParam Nat) (e : Exp) (e' : outParam Exp) :
    Prop where
  pureExecCtx : PureExec φ n e e'

/-- The items of HeapLang's contexts (for `simp`). -/
theorem fillItem_eq (Ki : ECtxItem) (e : Exp) : EctxItemLanguage.fillItem Ki e = Ki.fill e := rfl

namespace PureExecCtx

/-- The redex itself. -/
instance (priority := low) ofPureExec {φ : Prop} {n : Nat} {e e' : Exp} [h : PureExec φ n e e'] :
    PureExecCtx φ n e e' :=
  ⟨h⟩

/-- The redex is inside a context item. -/
theorem fillItem {φ : Prop} {n : Nat} {e e' : Exp} (Ki : ECtxItem) (h : PureExecCtx φ n e e') :
    PureExecCtx φ n (Ki.fill e) (Ki.fill e') :=
  ⟨Iris.ProgramLogic.Language.pureExec_fill (fill [Ki]) h.pureExecCtx⟩

variable {φ : Prop} {n : Nat} {e e' e₀ e₁ e₂ : Exp} {v v₁ v₂ : Val}

/-! The instances, one for each context item: the redex is in the item's hole. -/

instance appR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.app e₁ e) (.app e₁ e') :=
  fillItem (.appR e₁) h
instance appL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.app e (.ofVal v₂)) (.app e' (.ofVal v₂)) :=
  fillItem (.appL v₂) h
instance unOp {op : UnOp} [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.unop op e) (.unop op e') :=
  fillItem (.unOp op) h
instance binOpR {op : BinOp} [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.binop op e₁ e) (.binop op e₁ e') :=
  fillItem (.binOpR op e₁) h
instance binOpL {op : BinOp} [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.binop op e (.ofVal v₂)) (.binop op e' (.ofVal v₂)) :=
  fillItem (.binOpL op v₂) h
instance «if» [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.if e e₁ e₂) (.if e' e₁ e₂) :=
  fillItem (.if e₁ e₂) h
instance pairR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.pair e₁ e) (.pair e₁ e') :=
  fillItem (.pairR e₁) h
instance pairL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.pair e (.ofVal v₂)) (.pair e' (.ofVal v₂)) :=
  fillItem (.pairL v₂) h
instance fst [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.fst e) (.fst e') :=
  fillItem .fst h
instance snd [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.snd e) (.snd e') :=
  fillItem .snd h
instance injL [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.injL e) (.injL e') :=
  fillItem .injL h
instance injR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.injR e) (.injR e') :=
  fillItem .injR h
instance case [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.case e e₁ e₂) (.case e' e₁ e₂) :=
  fillItem (.case e₁ e₂) h
instance allocNR [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.allocN e₁ e) (.allocN e₁ e') :=
  fillItem (.allocNR e₁) h
instance allocNL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.allocN e (.ofVal v₂)) (.allocN e' (.ofVal v₂)) :=
  fillItem (.allocNL v₂) h
instance free [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.free e) (.free e') :=
  fillItem .free h
instance load [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.load e) (.load e') :=
  fillItem .load h
instance storeR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.store e₁ e) (.store e₁ e') :=
  fillItem (.storeR e₁) h
instance storeL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.store e (.ofVal v₂)) (.store e' (.ofVal v₂)) :=
  fillItem (.storeL v₂) h
instance xchgR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.xchg e₁ e) (.xchg e₁ e') :=
  fillItem (.xchgR e₁) h
instance xchgL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.xchg e (.ofVal v₂)) (.xchg e' (.ofVal v₂)) :=
  fillItem (.xchgL v₂) h
instance cmpXchgR [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.cmpXchg e₀ e₁ e) (.cmpXchg e₀ e₁ e') :=
  fillItem (.cmpXchgR e₀ e₁) h
instance cmpXchgM [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.cmpXchg e₀ e (.ofVal v₂)) (.cmpXchg e₀ e' (.ofVal v₂)) :=
  fillItem (.cmpXchgM e₀ v₂) h
instance cmpXchgL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.cmpXchg e (.ofVal v₁) (.ofVal v₂)) (.cmpXchg e' (.ofVal v₁) (.ofVal v₂)) :=
  fillItem (.cmpXchgL v₁ v₂) h
instance faaR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.faa e₁ e) (.faa e₁ e') :=
  fillItem (.faaR e₁) h
instance faaL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.faa e (.ofVal v₂)) (.faa e' (.ofVal v₂)) :=
  fillItem (.faaL v₂) h
instance label {t : String} [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.label t e) (.label t e') :=
  fillItem (.label t) h

end PureExecCtx

/-! ### Operations with a computed result

The instances that `PureExecCtx` finds for the operations: HeapLang's own instances
`instPureExecUnOp` and `instPureExecBinOp` leave the result an unconstrained output, which
instance search cannot return; these compute it (`UnOp.eval`, `BinOp.eval`), under the condition
that it is defined. Equality keeps HeapLang's own instance `instPureExecEqOp`, of a higher
priority, whose condition is the safety of the comparison. The results on literals are computed
by `lwp_expr_simp` (`BinOp.getD_eval_int`, `BinOp.getD_eval_bool`, `BinOp.getD_eval_loc`). -/

section Ops

/-- A unary operation, its result computed. -/
instance instPureExecUnOpEval {op : UnOp} {v : Val} :
    PureExec ((UnOp.eval op v).isSome) 1 (Exp.unop op (.ofVal v))
      (.ofVal ((UnOp.eval op v).getD v)) where
  pureExec h := by
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h
    have := (instPureExecUnOp (op := op) (v := v) (v' := v')).pureExec hv'
    simpa [hv'] using this

/-- A binary operation, its result computed; below `instPureExecEqOp`, which takes equality. -/
instance (priority := default + 5) instPureExecBinOpEval {op : BinOp} {v₁ v₂ : Val} :
    PureExec ((BinOp.eval op v₁ v₂).isSome) 1 (Exp.binop op (.ofVal v₁) (.ofVal v₂))
      (.ofVal ((BinOp.eval op v₁ v₂).getD v₁)) where
  pureExec h := by
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h
    have := (instPureExecBinOp (op := op) (v1 := v₁) (v2 := v₂) (v' := v')).pureExec hv'
    simpa [hv'] using this

/-- The result of an operation on two integers. -/
theorem BinOp.getD_eval_int {op : BinOp} {n₁ n₂ : Int} {v : Val} :
    (BinOp.eval op (.lit (.int n₁)) (.lit (.int n₂))).getD v =
      (Val.lit <$> op.evalInt n₁ n₂).getD v := by
  rw [BinOp.eval_lit_int]

/-- The result of an operation on two booleans. -/
theorem BinOp.getD_eval_bool {op : BinOp} {b₁ b₂ : Bool} {v : Val} :
    (BinOp.eval op (.lit (.bool b₁)) (.lit (.bool b₂))).getD v =
      (Val.lit <$> op.evalBool b₁ b₂).getD v := by
  rw [BinOp.eval_lit_bool]

/-- The result of an operation other than equality on a location. -/
theorem BinOp.getD_eval_loc {op : BinOp} {l : Loc} {lit : BaseLit} {v : Val} (hop : op ≠ .eq) :
    (BinOp.eval op (.lit (.loc l)) (.lit lit)).getD v = (Val.lit <$> op.evalLoc l lit).getD v := by
  rw [BinOp.eval_lit_loc op l lit hop]

end Ops

open Iris.ProgramLogic.Language.Notation in
/-- The one pure step of the redex of `e` in its evaluation context, found by instance search: the
first step of a claim, which its introduction rules take. -/
theorem purePrimStep_of_pureExecCtx {φ : Prop} {e e' : Exp} [h : PureExecCtx φ 1 e e']
    (hφ : φ) : e -ᵖ-> e' :=
  match h.pureExecCtx.pureExec hφ with
  | .tail _ (.rfl _) hs => hs

/-! ## A subexpression in evaluation position -/

/-- `e'` is a subexpression of `e` in evaluation position, `e = fill K e'`, found by instance
search. -/
class InCtx (e' : Exp) (e : Exp) (K : outParam (List ECtxItem)) : Prop where
  eq_fill : fill K e' = e

namespace InCtx

/-- The subexpression itself. -/
instance (priority := high) refl {e : Exp} : InCtx e e [] := ⟨rfl⟩

/-- The subexpression is inside a context item. -/
theorem fillItem {e' e : Exp} {K : List ECtxItem} (Ki : ECtxItem) (h : InCtx e' e K) :
    InCtx e' (Ki.fill e) (K ++ [Ki]) :=
  ⟨by rw [EctxItemLanguage.fill_append, ← h.eq_fill]; rfl⟩

variable {e e' e₀ e₁ e₂ : Exp} {K : List ECtxItem} {v₁ v₂ : Val}

/-! The instances, one for each context item: the subexpression is in the item's hole. -/

instance appR [h : InCtx e' e K] : InCtx e' (.app e₁ e) (K ++ [.appR e₁]) :=
  fillItem (.appR e₁) h
instance appL [h : InCtx e' e K] : InCtx e' (.app e (.ofVal v₂)) (K ++ [.appL v₂]) :=
  fillItem (.appL v₂) h
instance unOp {op : UnOp} [h : InCtx e' e K] : InCtx e' (.unop op e) (K ++ [.unOp op]) :=
  fillItem (.unOp op) h
instance binOpR {op : BinOp} [h : InCtx e' e K] :
    InCtx e' (.binop op e₁ e) (K ++ [.binOpR op e₁]) :=
  fillItem (.binOpR op e₁) h
instance binOpL {op : BinOp} [h : InCtx e' e K] :
    InCtx e' (.binop op e (.ofVal v₂)) (K ++ [.binOpL op v₂]) :=
  fillItem (.binOpL op v₂) h
instance «if» [h : InCtx e' e K] : InCtx e' (.if e e₁ e₂) (K ++ [.if e₁ e₂]) :=
  fillItem (.if e₁ e₂) h
instance pairR [h : InCtx e' e K] : InCtx e' (.pair e₁ e) (K ++ [.pairR e₁]) :=
  fillItem (.pairR e₁) h
instance pairL [h : InCtx e' e K] : InCtx e' (.pair e (.ofVal v₂)) (K ++ [.pairL v₂]) :=
  fillItem (.pairL v₂) h
instance fst [h : InCtx e' e K] : InCtx e' (.fst e) (K ++ [.fst]) := fillItem .fst h
instance snd [h : InCtx e' e K] : InCtx e' (.snd e) (K ++ [.snd]) := fillItem .snd h
instance injL [h : InCtx e' e K] : InCtx e' (.injL e) (K ++ [.injL]) := fillItem .injL h
instance injR [h : InCtx e' e K] : InCtx e' (.injR e) (K ++ [.injR]) := fillItem .injR h
instance case [h : InCtx e' e K] : InCtx e' (.case e e₁ e₂) (K ++ [.case e₁ e₂]) :=
  fillItem (.case e₁ e₂) h
instance allocNR [h : InCtx e' e K] : InCtx e' (.allocN e₁ e) (K ++ [.allocNR e₁]) :=
  fillItem (.allocNR e₁) h
instance allocNL [h : InCtx e' e K] : InCtx e' (.allocN e (.ofVal v₂)) (K ++ [.allocNL v₂]) :=
  fillItem (.allocNL v₂) h
instance free [h : InCtx e' e K] : InCtx e' (.free e) (K ++ [.free]) := fillItem .free h
instance load [h : InCtx e' e K] : InCtx e' (.load e) (K ++ [.load]) := fillItem .load h
instance storeR [h : InCtx e' e K] : InCtx e' (.store e₁ e) (K ++ [.storeR e₁]) :=
  fillItem (.storeR e₁) h
instance storeL [h : InCtx e' e K] : InCtx e' (.store e (.ofVal v₂)) (K ++ [.storeL v₂]) :=
  fillItem (.storeL v₂) h
instance xchgR [h : InCtx e' e K] : InCtx e' (.xchg e₁ e) (K ++ [.xchgR e₁]) :=
  fillItem (.xchgR e₁) h
instance xchgL [h : InCtx e' e K] : InCtx e' (.xchg e (.ofVal v₂)) (K ++ [.xchgL v₂]) :=
  fillItem (.xchgL v₂) h
instance cmpXchgR [h : InCtx e' e K] :
    InCtx e' (.cmpXchg e₀ e₁ e) (K ++ [.cmpXchgR e₀ e₁]) :=
  fillItem (.cmpXchgR e₀ e₁) h
instance cmpXchgM [h : InCtx e' e K] :
    InCtx e' (.cmpXchg e₀ e (.ofVal v₂)) (K ++ [.cmpXchgM e₀ v₂]) :=
  fillItem (.cmpXchgM e₀ v₂) h
instance cmpXchgL [h : InCtx e' e K] :
    InCtx e' (.cmpXchg e (.ofVal v₁) (.ofVal v₂)) (K ++ [.cmpXchgL v₁ v₂]) :=
  fillItem (.cmpXchgL v₁ v₂) h
instance faaR [h : InCtx e' e K] : InCtx e' (.faa e₁ e) (K ++ [.faaR e₁]) :=
  fillItem (.faaR e₁) h
instance faaL [h : InCtx e' e K] : InCtx e' (.faa e (.ofVal v₂)) (K ++ [.faaL v₂]) :=
  fillItem (.faaL v₂) h
instance label {t : String} [h : InCtx e' e K] : InCtx e' (.label t e) (K ++ [.label t]) :=
  fillItem (.label t) h

end InCtx

/-! ## The token after a bind -/

section Token

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ThreadMapIn B]

/-- The token of a value in a context that a bind extended is the token of the value filled in
the bind's context: the token in step with the goal once the bound expression returns. -/
theorem threadExpr_append_ofVal (i : ThreadId) (K C : List ECtxItem) (v : Val) :
    (threadExpr i (K ++ C) (ofVal v) : iProp B GF) =
      threadExpr i C (fill K (ofVal v)) := by
  unfold threadExpr
  rw [EctxItemLanguage.fill_append]

end Token

/-! ## The bookkeeping of a step -/

section Steps

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- What a step takes that observes no witness: the bill and one unit of its fuel. -/
theorem stepPre_nil (i : ThreadId) (D : OblIds) :
    thCarriers i D ⊢ Obl.fuels D 1 -∗ (stepPre i D ∅ : iProp B GF) := by
  iintro HD HF
  simp only [stepPre]
  iframe HD HF
  iapply Wit.layers_empty

/-- What a step takes that observes the witness `k`: the bill, one unit of its fuel and the
layer of `k`. -/
theorem stepPre_wit (i : ThreadId) (D : OblIds) (k : OblId) (ℓ : Layer) :
    thCarriers i D ⊢ Obl.fuels D 1 -∗ Wit.layer k ℓ -∗ (stepPre i D {k} : iProp B GF) := by
  iintro HD HF Hk
  simp only [stepPre]
  iframe HD HF
  iapply Wit.layers_singleton k ℓ $$ Hk

end Steps

/-! ## The lemmas of the tactics -/

section Tactic

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B] [TraceIn Exp State Empty B] {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type}
  [ModelIn Idx B] [FairChoices Idx]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Val} {r g : LConf B GF Exp Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {C : List ECtxItem} {Φ : Val → iProp B GF}

/-- The `n` pure steps of the redex of `e`, paid with `n` of the `n + m` units of fuel of the
bill `D`, for the witnesses `R`, which get their credits. -/
theorem tac_lwp_pure {e e' : Exp} {φ : Prop} {n : Nat} [hpe : PureExecCtx φ n e e'] (hφ : φ)
    (hn : 0 < n) :
    threadExpr i C e ⊢
      (∃ (D : OblIds) (m : Nat) (R : OblIds),
        (thCarriers i D ∗ Obl.fuels D ((n + m : Nat) : Measure) ∗ Wit.layers R) ∗
        (thCarriers i D -∗ Obl.fuels D (m : Measure) -∗ Wit.creds R -∗
          threadExpr i C e' -∗ mupd β d E E (glwp β d J g g i E e' Φ))) -∗
      glwp β d J r g i E e Φ := by
  haveI := hpe.pureExecCtx
  iintro HT ⟨%D, %m, %R, ⟨HD, HF, HR⟩, H⟩
  icases Obl.fuels_add n m D $$ HF with ⟨HF, HFm⟩
  iapply glwp_pure_step n hn hφ
  iframe HT HD HF HR
  iintro HT HD HW
  iapply H $$ HD HFm HW HT

/-- One pure step of the redex of `e` that observes no witness, paid with one of the `m + 1`
units of fuel of the bill `D`; the bill, the `m` units and the token at the reduct come back. -/
theorem tac_lwp_step {e e' : Exp} {φ : Prop} [PureExecCtx φ 1 e e'] (hφ : φ) {D : OblIds}
    {m : Nat} :
    threadExpr i C e ⊢ thCarriers i D -∗ Obl.fuels D ((m + 1 : Nat) : Measure) -∗
      (thCarriers i D -∗ Obl.fuels D (m : Measure) -∗ threadExpr i C e' -∗
        mupd β d E E (glwp β d J g g i E e' Φ)) -∗
      glwp β d J r g i E e Φ := by
  iintro HT HD HF H
  iapply tac_lwp_pure hφ Nat.one_pos $$ HT
  iexists D, m, ∅
  isplitl [HD HF]
  · rw [Nat.add_comm 1 m]
    iframe HD HF
    iapply Wit.layers_empty
  iintro HD HF - HT
  iapply H $$ HD HF HT

/-- Binding the subexpression `e'` of `e = fill K e'`: the token moves `K` into its context. -/
theorem tac_lwp_bind (e' : Exp) {e : Exp} {K : List ECtxItem} [h : InCtx e' e K] :
    threadExpr i C e ⊢
      (threadExpr i (K ++ C) e' -∗
        glwp β d J r g i E e' (fun v => glwp β d J r g i E (fill K (ofVal v)) Φ)) -∗
      glwp β d J r g i E e Φ := by
  obtain ⟨rfl⟩ := h
  iintro HT H
  iapply glwp_bind K
  iapply H
  iapply (threadExpr_fill i C K e').mp $$ HT

/-- Binding the subexpression `e'` of `e = fill K e'`, not a value: the step of `e'` makes the
guarded hypothesis current, so `e'` is at `⊥ g` and the continuation at `g g`. -/
theorem tac_lwp_bind_guarded (e' : Exp) {e : Exp} {K : List ECtxItem} [h : InCtx e' e K]
    (he : toVal e' = none) :
    threadExpr i C e ⊢
      (threadExpr i (K ++ C) e' -∗
        glwp β d J ⊥ g i E e' (fun v => glwp β d J g g i E (fill K (ofVal v)) Φ)) -∗
      glwp β d J r g i E e Φ := by
  obtain ⟨rfl⟩ := h
  iintro HT H
  iapply glwp_bind_guarded K he
  isplitl [HT H]
  · iapply H
    iapply (threadExpr_fill i C K e').mp $$ HT
  · iintro %v Hv
    iexact Hv

end Tactic

end Lantana.HeapLang

end
