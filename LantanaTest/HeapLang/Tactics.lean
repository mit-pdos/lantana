/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Tactics
public import Lantana.ProgramLogic.WeakestPre.Call

/-! # Tests of HeapLang's step tactics

At a closed base with the heap, the thread map and the cells of the model and of the trace
layer: the instance searches of the redex and of a subexpression; a step that observes a witness
by `tac_lwp_pure`; one example for each form of `lwp_pure`, `lwp_pures`, `lwp_bind` and
`lwp_expr_simp`; each refusal, pinned by its message; a step at the hypotheses `r g` ends at
`g g`, and a plain goal stays plain; a loop by `lwp_cofix` with `lwp_pures` in its body; and a
client of an operation given by triples, once and in a loop. See
`Lantana/HeapLang/Tactics.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Tactics

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open Ordinals (Ordinal)

/-- The base of the tests: the heap, the thread map, and the cells of the model, with no fair
choice, and of the trace layer of HeapLang. -/
def Base : Type 2 :=
  HeapR Loc (Option Val) HeapF × ThreadMapR × ModelR Empty × TraceR Exp State Empty

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The heap in the base. -/
instance Base.heapLangIn : HeapLangIn Base := by unfold Base; infer_instance

/-- The thread map in the base. -/
instance Base.threadMapIn : ThreadMapIn Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Empty Base := by unfold Base; infer_instance

/-- The cells of the trace layer in the base. -/
instance Base.traceIn : TraceIn Exp State Empty Base := by unfold Base; infer_instance

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Val} {r g : LConf Base GF Exp Val → iProp Base GF}
  {i : ThreadId} {E : NSet Name} {C : List ECtxItem} {D : OblIds}

/-! ## The redex and the subexpression, by instance search -/

example : PureExecCtx True 1 hl((if #true then #1 else #2) + #3) hl(#1 + #3) := inferInstance

/-- An operation steps under the condition that its result is defined, the result computed by
`UnOp.eval` or `BinOp.eval`. -/
example : PureExecCtx ((UnOp.eval .neg hl_val(#false)).isSome) 1 hl(if ~#false then #1 else #2)
    hl(if v(&((UnOp.eval .neg hl_val(#false)).getD hl_val(#false))) then #1 else #2) :=
  inferInstance

example (n : Int) : PureExecCtx ((BinOp.eval .minus hl_val(#n) hl_val(#1)).isSome) 1
    hl(#n - #1) hl(v(&((BinOp.eval .minus hl_val(#n) hl_val(#1)).getD hl_val(#n)))) :=
  inferInstance

/-- Equality keeps its own instance, whose condition is the safety of the comparison. -/
example (n : Int) : PureExecCtx (hl_val(#n).compareSafe hl_val(#0)) 1 hl(#n = #0)
    hl(#(hl_val(#n) == hl_val(#0))) :=
  inferInstance

example (l : Loc) : InCtx hl(!#l) hl(!#l + #1) ([] ++ [.binOpL .plus hl_val(#1)]) :=
  inferInstance

/-! ## A step that observes a witness

`tac_lwp_pure` leaves the payment as an existential: the witness `k` pays its layer and gets its
credit back. -/

example (k : OblId) (ℓ : Layer) (Φ : Val → iProp Base GF) :
    threadExpr i C hl((if #true then #1 else #2) + #3) ∗ thCarriers i D ∗
      Obl.fuels D ((1 + 2 : Nat) : Measure) ∗ Wit.layer k ℓ ∗
      (threadExpr i C hl(#1 + #3) -∗ thCarriers i D -∗ Obl.fuels D ((2 : Nat) : Measure) -∗
        Wit.creds {k} -∗ glwp β d J g g i E hl(#1 + #3) Φ)
      ⊢ glwp β d J r g i E hl((if #true then #1 else #2) + #3) Φ := by
  iintro ⟨HT, HD, HF, Hk, H⟩
  iapply tac_lwp_pure trivial Nat.one_pos $$ HT
  iexists D, 2, {k}
  isplitl [HD HF Hk]
  · iframe HD HF
    iapply Wit.layers_singleton k ℓ $$ Hk
  iintro HD HF HW HT
  imodintro
  iapply H $$ HT HD HF HW

/-! ## `lwp_pure` -/

/-- The hypotheses named; the fuel left comes back under its name, and the reduct is
computed. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if ~#false then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#1) -∗ thCarriers i D -∗ glwp β d J g g i E hl(#1) Φ)
      ⊢ glwp β d J r g i E hl(if ~#false then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pure HT HD HF
  lwp_pure HT HD HF
  iapply H $$ HT HD

/-- The hypotheses found: a beta step, then an addition, after the substitution is computed. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, x + #1) #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      glwp β d J r g i E hl(v(λ x, x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pure
  lwp_pure
  iapply glwp_value
  iapply H $$ HT

/-- A symbolic amount of fuel; the fuel left is given back. -/
example (n : Nat) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗
      Obl.fuels D ((n + 1 : Nat) : Measure) ∗
      (threadExpr i C hl(#1) -∗ thCarriers i D -∗ Obl.fuels D (n : Measure) -∗ Φ hl_val(#1))
      ⊢ glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pure
  iapply glwp_value
  iapply H $$ HT HD HF

/-- The step at a redex that unifies with a pattern. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl((if #true then #1 else #2) + #3) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#4) -∗ Φ hl_val(#4))
      ⊢ glwp β d J r g i E hl((if #true then #1 else #2) + #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pure (if _ then _ else _)
  lwp_pure (_ + _)
  iapply glwp_value
  iapply H $$ HT

/-! ## `lwp_pures` -/

/-- A beta step, a comparison of closed values, a conditional and an addition. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Obl.fuels D 5 ∗ (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      glwp β d J r g i E hl(v(λ x, if x = #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply glwp_value
  iapply H $$ HT

/-- A comparison of a value with itself, the value not closed, and the conditional on it. -/
example (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #n = #n then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#1) -∗ Φ hl_val(#1)) ⊢
      glwp β d J r g i E hl(if #n = #n then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply glwp_value
  iapply H $$ HT

/-- A literal written as a sum with a variable, as the sum prints. -/
example (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#(n + 1) + #1) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      (threadExpr i C hl(#(n + 1 + 1)) -∗ Φ hl_val(#(n + 1 + 1))) ⊢
      glwp β d J r g i E hl(#(n + 1) + #1) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply glwp_value
  iapply H $$ HT

/-- A literal written with a constructor is the literal of the coerced value. -/
example (l : Loc) (k : Int) (b : Bool) :
    hl_val(#(.loc l)) = hl_val(#l) ∧ hl_val(#(.int k)) = hl_val(#k) ∧
      hl_val(#(.bool b)) = hl_val(#b) ∧ hl_val(#(.unit)) = hl_val(#()) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- With the fuel of the four steps before it only, `lwp_pures` stops before the recursive
call. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(rec loop n := if n = #0 then #() else loop (n - #1)) #2) ∗
      thCarriers i D ∗ Obl.fuels D 4 ∗
      (threadExpr i C hl(v(rec loop n := if n = #0 then #() else loop (n - #1)) #1) -∗
        glwp β d J g g i E hl(v(rec loop n := if n = #0 then #() else loop (n - #1)) #1) Φ)
      ⊢ glwp β d J r g i E hl(v(rec loop n := if n = #0 then #() else loop (n - #1)) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply H $$ HT

/-- `lwp_pures` stops at a load, whose law is not a pure step. -/
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, !x + #1) #l) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(!#l + #1) -∗ glwp β d J g g i E hl(!#l + #1) Φ)
      ⊢ glwp β d J r g i E hl(v(λ x, !x + #1) #l) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply H $$ HT

/-- Without facts, `lwp_pures` stops at a conditional on a comparison of open values. -/
example (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #n ≤ #0 then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(if #(decide (n ≤ 0)) then #1 else #2) -∗
        glwp β d J g g i E hl(if #(decide (n ≤ 0)) then #1 else #2) Φ)
      ⊢ glwp β d J r g i E hl(if #n ≤ #0 then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply H $$ HT

/-- `lwp_pures [hn]` decides `n ≤ 0` by the fact `hn` and goes on with the branch. -/
example (n : Int) (hn : n ≤ 0) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #n ≤ #0 then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#1) -∗ Φ hl_val(#1)) ⊢
      glwp β d J r g i E hl(if #n ≤ #0 then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures [hn]
  iapply glwp_value
  iapply H $$ HT

/-- With the negation, the other branch; a fact may be any term. -/
example (n : Int) (hn : 0 < n) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #n ≤ #0 then #1 else #n - #1) ∗ thCarriers i D ∗ Obl.fuels D 3 ∗
      (threadExpr i C hl(#(n - 1)) -∗ Φ hl_val(#(n - 1))) ⊢
      glwp β d J r g i E hl(if #n ≤ #0 then #1 else #n - #1) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures [(by omega : ¬ n ≤ 0)]
  iapply glwp_value
  iapply H $$ HT

/-- Equalities of open values, decided by `x ≠ y` and by `x = y`, one after the other. -/
example (a b c : Int) (hab : a ≠ b) (hbc : b = c) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #a = #b then #1 else if #b = #c then #2 else #3) ∗ thCarriers i D ∗
      Obl.fuels D 4 ∗ (threadExpr i C hl(#2) -∗ Φ hl_val(#2)) ⊢
      glwp β d J r g i E hl(if #a = #b then #1 else if #b = #c then #2 else #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures [hab, hbc]
  iapply glwp_value
  iapply H $$ HT

/-- A comparison that the facts do not decide stays, and `lwp_pures` stops at it. -/
example (m : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #m ≤ #0 then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(if #(decide (m ≤ 0)) then #1 else #2) -∗
        glwp β d J g g i E hl(if #(decide (m ≤ 0)) then #1 else #2) Φ)
      ⊢ glwp β d J r g i E hl(if #m ≤ #0 then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures [Int.le_refl 0]
  iapply H $$ HT

/-! ## `lwp_bind` -/

/-- At `r = ⊥` the bind of an expression that is not a value is guarded: the continuation is at
`g g`. The token follows the bound expression and leaves its context again when it returns. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl((if #true then #1 else #2) + #3) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      (threadExpr i C hl(#1 + #3) -∗ glwp β d J g g i E hl(#1 + #3) Φ)
      ⊢ plwp β d J g i E hl((if #true then #1 else #2) + #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_bind hl(if #true then #1 else #2)
  lwp_pure
  iapply glwp_value
  lwp_expr_simp
  iapply H $$ HT

/-- At `r g` the bind keeps the hypotheses; the token is named, and the step after the bound
expression returns computes the continuation and the token first. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl((if #true then #1 else #2) + #3) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#4) -∗ glwp β d J g g i E hl(#4) Φ)
      ⊢ glwp β d J r g i E hl((if #true then #1 else #2) + #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_bind hl(if #true then #1 else #2) HT
  lwp_pure HT HD HF
  iapply glwp_value
  lwp_pure
  iapply H $$ HT

/-- A subexpression written with holes: the first in evaluation position, from the outside, that
unifies with it. -/
example (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl((if #true then #n else #2) + #3) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      (threadExpr i C hl(#n + #3) -∗ glwp β d J g g i E hl(#n + #3) Φ)
      ⊢ plwp β d J g i E hl((if #true then #n else #2) + #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_bind hl(if _ then _ else _)
  lwp_pure
  iapply glwp_value
  lwp_expr_simp
  iapply H $$ HT

/-- The bind of the whole expression changes nothing. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      (threadExpr i C hl(#1) -∗ glwp β d J g g i E hl(#1) Φ)
      ⊢ glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_bind hl(if #true then #1 else #2)
  lwp_pure
  iapply H $$ HT

/-! ## `lwp_expr_simp` -/

/-- The substitution, the context and the arithmetic are computed in the goal and in the
token. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C (Exp.subst (.named "x") hl_val(#2) hl(x + #((1 + 1 : Int)))) ∗
      (threadExpr i C hl(#2 + #2) -∗ glwp β d J r g i E hl(#2 + #2) Φ)
      ⊢ glwp β d J r g i E (Exp.subst (.named "x") hl_val(#2) hl(x + #((1 + 1 : Int)))) Φ := by
  iintro ⟨HT, H⟩
  lwp_expr_simp
  iapply H $$ HT

/-! ## The refusals -/

/-- error: lwp_pure: the expression is a value -/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1) ∗ thCarriers i D ∗ Obl.fuels D 2 ⊢ glwp β d J r g i E hl(#1) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pure

/--
error: lwp_pures: no hypothesis threadExpr i _
  hl(if #true then #1 else #2)
(the token of the thread)
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1) ∗ thCarriers i D ∗ Obl.fuels D 2 ⊢
      glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pures

/-- error: lwp_pure: no hypothesis thCarriers i _ (the bill of the thread) -/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ Obl.fuels D 2 ⊢
      glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HF⟩
  lwp_pure

/-- error: lwp_pure: no hypothesis Obl.fuels D _ (the fuel of the bill of the thread) -/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ⊢
      glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD⟩
  lwp_pure

/-- The cost of the test below: a definition, which the search for a unit of fuel does not
unfold. -/
def cost (k : Nat) : Nat := k + 1

/-- Of two fuels the one with a unit as written is taken: the amount `cost k` has one only by
unfolding `cost`, which the step lemma does not do. -/
example (k : Nat) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      Obl.fuels D ↑(cost k) ∗
      (threadExpr i C hl(#1) -∗ Obl.fuels D ↑(cost k) -∗ glwp β d J g g i E hl(#1) Φ) ⊢
      glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, HF', H⟩
  lwp_pure
  iapply H $$ HT HF'

/--
error: lwp_pure: no unit of fuel left in HF : Obl.fuels D 0 for a step of
  hl(if #true then #1 else #2)
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 0 ⊢
      glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pure

-- `lwp_pures` that takes no step for want of fuel fails with the message of `lwp_pure`.
/--
error: lwp_pures: no unit of fuel left in HF : Obl.fuels D 0 for a step of
  hl(if #true then #1 else #2)
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 0 ⊢
      glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pures

/-- `lwp_pures` that runs out of fuel after a step keeps the step; the fuel left is `0`. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 + #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      (threadExpr i C hl(#1 + #1) -∗ Obl.fuels D 0 -∗ glwp β d J g g i E hl(#1 + #1) Φ)
      ⊢ glwp β d J r g i E hl(if #true then #1 + #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply H $$ HT HF

-- The step tactic after it names the fuel and the expression where it stopped.
/--
error: lwp_pure: no unit of fuel left in HF : Obl.fuels D ↑0 for a step of
  hl((#1 + #1))
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 + #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 1 ⊢
      glwp β d J r g i E hl(if #true then #1 + #1 else #2) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pures
  lwp_pure

/--
error: lwp_pures: no one-step pure redex in
  hl(!#l)
-/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 2 ⊢ glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pures

/--
error: lwp_pures: the pure condition
  v.compareSafe w = true
is not proved by trivial or decide
-/
#guard_msgs in
example (v w : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(&v = &w) ∗ thCarriers i D ∗ Obl.fuels D 2 ⊢
      glwp β d J r g i E hl(&v = &w) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pures

/-- A pure condition that `trivial` and `decide` do not prove is left as a goal, after the goal
of the proof mode. -/
example (v w : Val) (h : v.compareSafe w = true ∧ True) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(&v = &w) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (∀ e, threadExpr i C e -∗ glwp β d J g g i E e Φ) ⊢
      glwp β d J r g i E hl(&v = &w) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pure
  case hφ => exact h.1
  iapply H $$ HT

/--
error: lwp_pure: the pure redex
  hl(if #true then #1 else #2)
does not match the pattern _ + _
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ⊢
      glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pure (_ + _)

/-- error: lwp_pure: the goal is not a glwp of HeapLang in the proof mode -/
#guard_msgs in
example (P : iProp Base GF) : P ⊢ P := by
  iintro HP
  lwp_pure

/--
error: lwp_bind: no subexpression
  hl((!#l + #2))
in evaluation position in
  hl((!#l + #1))
-/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l + #1) ⊢ glwp β d J r g i E hl(!#l + #1) Φ := by
  iintro HT
  lwp_bind hl(!#l + #2)

/--
error: lwp_bind: no subexpression
  hl(_ ← _)
in evaluation position in
  hl((!#l + #1))
-/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l + #1) ⊢ glwp β d J r g i E hl(!#l + #1) Φ := by
  iintro HT
  lwp_bind hl(_ ← _)

/-- error: lwp_expr_simp: no progress -/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1) ⊢ glwp β d J r g i E hl(#1) Φ := by
  iintro HT
  lwp_expr_simp

/-! ## The hypotheses after a step

A step at `r g` ends at `g g` (the hypothesis `H` closes only that goal), and a plain goal stays
plain. -/

example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Obl.fuels D 5 ∗ (threadExpr i C hl(#3) -∗ glwp β d J g g i E hl(#3) Φ) ⊢
      glwp β d J r g i E hl(v(λ x, if x = #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply H $$ HT

example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Obl.fuels D 5 ∗ (threadExpr i C hl(#3) -∗ plwp β d J ⊥ i E hl(#3) Φ) ⊢
      plwp β d J ⊥ i E hl(v(λ x, if x = #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply H $$ HT

/-! ## A loop

A counter that counts for ever: its bill is empty, so the fuel of each round comes from
nothing; `lwp_pures` takes the two steps of a round and stops before the recursive call, where
the coinduction hypothesis applies, with fuel left; `lwp_pure` steps on. -/

/-- The counter. -/
def counter : Val := hl_val(rec loop x := loop (x + #1))

/-- The counter from any integer, by `lwp_cofix` generalized over it. -/
theorem counter_spec (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(&counter) #n) ∗ thCarriers i ∅ ⊢
      plwp β d J ⊥ i E hl(v(&counter) #n) Φ := by
  iintro ⟨HT, HD⟩
  lwp_cofix as IH generalizing %n
  ihave HF : Obl.fuels ∅ 5 $$ []
  · iapply Obl.fuels_empty
  unfold counter
  lwp_pures
  iapply IH $$ %(n + 1) HT HD

/-- After the stop, `lwp_pure` takes the recursive call, and `lwp_pures` the next round. -/
example (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(&counter) #n) ∗ thCarriers i ∅ ⊢
      plwp β d J ⊥ i E hl(v(&counter) #n) Φ := by
  iintro ⟨HT, HD⟩
  lwp_cofix as IH generalizing %n
  ihave HF : Obl.fuels ∅ 5 $$ []
  · iapply Obl.fuels_empty
  unfold counter
  lwp_pures
  lwp_pure
  lwp_pures
  iapply IH $$ %(n + 1 + 1) HT HD

/-! ## An operation given by triples

At a call specification, the steps keep it; a client calls an operation in a context, once and
in a loop by `lwp_cofix`. -/

/-- The operation `f #l` reads the location `l`, at any mask; the caller's token is in the
context `a.2.2`. -/
abbrev readSpec (f : Val) : LCallSpec Base GF Exp Val :=
  .triples (α := Loc × Val × List ECtxItem)
    (fun a i => iprop(threadExpr i a.2.2 hl(v(&f) #(a.1)) ∗ thCarriers i ∅ ∗ a.1 ↦ a.2.1))
    (fun a => hl(v(&f) #(a.1))) (fun _ => ∅)
    (fun a i w => iprop(⌜w = a.2.1⌝ ∗ threadExpr i a.2.2 (.ofVal a.2.1) ∗ thCarriers i ∅ ∗
      a.1 ↦ a.2.1))

/-- A client that calls `f #l` in a context, with pure steps before and after the call, against
`readSpec f ∪ J`. -/
theorem client_spec (f : Val) (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(let y := #1 + #1; v(&f) #l + y) ∗ thCarriers i ∅ ∗ l ↦ hl_val(#3) ∗
      (threadExpr i C hl(#5) -∗ Φ hl_val(#5))
      ⊢ plwp β d (readSpec f ∪ J) ⊥ i E hl(let y := #1 + #1; v(&f) #l + y) Φ := by
  iintro ⟨HT, HD, Hl, HΦ⟩
  ihave HF : Obl.fuels ∅ 10 $$ []
  · iapply Obl.fuels_empty
  lwp_pures
  lwp_bind hl(v(&f) #l)
  iapply LCallSpec.glwp_call_triples LCallSpec.le_union_left (l, hl_val(#3), _)
    Iris.Std.LawfulSet.empty_subset rfl
  isplitl [HT HD Hl]
  · iframe
  iintro %w ⟨%hw, HT, HD, Hl⟩
  subst hw
  lwp_pures
  iapply glwp_value
  iapply HΦ $$ HT

/-- A loop that calls `f` for ever. -/
def reader (f : Val) : Val := hl_val(rec loop x := v(&f) x; loop x)

/-- The loop against any `J` that contains `readSpec f`, by `lwp_cofix`. -/
theorem reader_spec (f : Val) (hJ : readSpec f ≤ J) (l : Loc) (v : Val)
    (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(&(reader f)) #l) ∗ thCarriers i ∅ ∗ l ↦ v
      ⊢ plwp β d J ⊥ i E hl(v(&(reader f)) #l) Φ := by
  iintro ⟨HT, HD, Hl⟩
  lwp_cofix as IH
  ihave HF : Obl.fuels ∅ 3 $$ []
  · iapply Obl.fuels_empty
  unfold reader
  lwp_pure
  lwp_bind hl(v(&f) #l)
  iapply LCallSpec.glwp_call_triples hJ (l, v, _) Iris.Std.LawfulSet.empty_subset rfl
  isplitl [HT HD Hl]
  · iframe
  iintro %w ⟨%hw, HT, HD, Hl⟩
  subst hw
  lwp_pures
  iapply IH $$ HT HD Hl

end LantanaTest.HeapLang.Tactics

end
