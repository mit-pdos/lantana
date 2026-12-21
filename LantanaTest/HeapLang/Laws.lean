/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticsHeap
public import LantanaTest.HeapLang.Tactics

/-! # Tests of HeapLang's laws and step tactics

At the closed base of `LantanaTest/HeapLang/Tactics.lean`: a pure step whose payment is left to
the proof (`tac_lwp_pure`), the load law in an evaluation context, the operations of the general
instances, and the step tactics that find their hypotheses (`lwp_pure`, `lwp_pures`, `lwp_bind`),
their refusals included. The steps of the heap by their tactics are
`LantanaTest/HeapLang/TacticsHeap.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Laws

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open LantanaTest.HeapLang.Tactics (Base)
open Ordinals (Ordinal)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Val} {r g : LConf Base GF Exp Val → iProp Base GF}
  {i : ThreadId} {E : NSet Name} {C : List ECtxItem} {D R : OblIds}

/-! ## A pure step in a context, then a load in a context -/

example : PureExecCtx True 1 hl((if #true then #1 else #2) + #3) hl(#1 + #3) := inferInstance

example (Φ : Val → iProp Base GF) :
    threadExpr i C hl((if #true then #1 else #2) + #3) ∗ thCarriers i D ∗
      Obl.fuels D ((1 + 2 : Nat) : Measure) ∗
      (threadExpr i C hl(#1 + #3) -∗ thCarriers i D -∗ Obl.fuels D ((2 : Nat) : Measure) -∗
        mupd β d E E (plwp β d J ⊥ i E hl(#1 + #3) Φ))
      ⊢ plwp β d J ⊥ i E hl((if #true then #1 else #2) + #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  iapply tac_lwp_pure trivial Nat.one_pos $$ HT
  iexists D, 2, ∅
  isplitl [HD HF]
  · iframe
    iapply Wit.layers_empty
  iintro HD HF - HT
  iapply H $$ HT HD HF

example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, x + #1) #2) ∗ thCarriers i D ∗
      Obl.fuels D ((1 + 0 : Nat) : Measure) ∗
      (threadExpr i C hl(#2 + #1) -∗ mupd β d E E (plwp β d J ⊥ i E hl(#2 + #1) Φ))
      ⊢ plwp β d J ⊥ i E hl(v(λ x, x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  iapply tac_lwp_pure trivial Nat.one_pos $$ HT
  lwp_expr_simp
  iexists D, 0, ∅
  isplitl [HD HF]
  · iframe
    iapply Wit.layers_empty
  iintro - - - HT
  iapply H $$ HT

example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l + #1) ∗ stepPre i D R ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ stepPost i D R -∗ l ↦ v -∗
        plwp β d J ⊥ i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ plwp β d J ⊥ i E hl(!#l + #1) Φ := by
  iintro ⟨HT, Hpre, Hl, HΦ⟩
  lwp_bind hl(!#l) HT
  iapply glwp_load l (DFrac.own 1) v $$ [HT Hpre Hl]
  · iframe
  · iintro ⟨HT, Hpost, Hl⟩
    lwp_expr_simp
    iapply HΦ $$ HT Hpost Hl

/-! ## Operations with a computed result

An operation steps under the condition that its result is defined; `lwp_pure` writes the result
as a literal, so that `lwp_pure` and `lwp_bind` apply again. -/

example : PureExecCtx ((UnOp.eval .neg hl_val(#false)).isSome) 1 hl(if ~#false then #1 else #2)
    hl(if v(&((UnOp.eval .neg hl_val(#false)).getD hl_val(#false))) then #1 else #2) :=
  inferInstance

example (n : Int) : PureExecCtx ((BinOp.eval .minus hl_val(#n) hl_val(#1)).isSome) 1
    hl(#n - #1) hl(v(&((BinOp.eval .minus hl_val(#n) hl_val(#1)).getD hl_val(#n)))) :=
  inferInstance

example (n : Int) : PureExecCtx ((BinOp.eval .le hl_val(#n) hl_val(#0)).isSome) 1
    hl(#n ≤ #0) hl(v(&((BinOp.eval .le hl_val(#n) hl_val(#0)).getD hl_val(#n)))) :=
  inferInstance

example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if ~#false then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#1) -∗ thCarriers i D -∗ plwp β d J ⊥ i E hl(#1) Φ)
      ⊢ plwp β d J ⊥ i E hl(if ~#false then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pure HT HD HF
  lwp_pure HT HD HF
  iapply H $$ HT HD

example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, !x + #1) #l) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ plwp β d J ⊥ i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ plwp β d J ⊥ i E hl(v(λ x, !x + #1) #l) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_pure HT HD HF
  lwp_bind hl(!#l) HT
  iapply glwp_load l (DFrac.own 1) v $$ [HT HD HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HD HF
  iintro ⟨HT, -, -⟩
  lwp_expr_simp
  iapply H $$ HT

/-! ## Step tactics that find their hypotheses

`lwp_pure`, `lwp_pures` and `lwp_bind`; on a value they fail with an error that `try`, `repeat`
and `fail_if_success` catch. -/

example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#1) -∗ Φ hl_val(#1))
      ⊢ plwp β d J ⊥ i E hl(#1) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  fail_if_success lwp_pure
  fail_if_success lwp_pures
  repeat lwp_pure
  iapply glwp_value
  iapply H $$ HT

/-- A beta step, then an addition (`lwp_pure` computes the substitution first). -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, x + #1) #2) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      plwp β d J ⊥ i E hl(v(λ x, x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pure
  lwp_pure
  iapply glwp_value
  iapply H $$ HT

/-- The comparison of closed values is computed. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Obl.fuels D 5 ∗ (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      plwp β d J ⊥ i E hl(v(λ x, if x = #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply glwp_value
  iapply H $$ HT

/-- `lwp_pures` stops at a load; `lwp_bind` finds the token. -/
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, !x + #1) #l) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ plwp β d J ⊥ i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ plwp β d J ⊥ i E hl(v(λ x, !x + #1) #l) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_pures
  lwp_bind hl(!#l)
  iapply glwp_load l (DFrac.own 1) v $$ [HT HD HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HD HF
  iintro ⟨HT, -, -⟩
  lwp_expr_simp
  iapply H $$ HT

/-- A symbolic amount of fuel; the fuel left is given back. -/
example (n : Nat) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗
      Obl.fuels D ((n + 1 : Nat) : Measure) ∗
      (threadExpr i C hl(#1) -∗ thCarriers i D -∗ Obl.fuels D (n : Measure) -∗ Φ hl_val(#1))
      ⊢ plwp β d J ⊥ i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply glwp_value
  iapply H $$ HT HD HF

/-- With the fuel of the four steps before it only, `lwp_pures` stops before the recursive
call; the run is not stopped by hand. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(rec loop n := if n = #0 then #() else loop (n - #1)) #2) ∗
      thCarriers i D ∗ Obl.fuels D 4 ∗
      (threadExpr i C hl(v(rec loop n := if n = #0 then #() else loop (n - #1)) #1) -∗
        plwp β d J ⊥ i E hl(v(rec loop n := if n = #0 then #() else loop (n - #1)) #1) Φ)
      ⊢ plwp β d J ⊥ i E hl(v(rec loop n := if n = #0 then #() else loop (n - #1)) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply H $$ HT

/-- The payment of a step left to the proof, with the token found by name. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl((if #true then #1 else #2) + #3) ∗ thCarriers i D ∗
      Obl.fuels D ((1 + 2 : Nat) : Measure) ∗
      (threadExpr i C hl(#1 + #3) -∗ thCarriers i D -∗ Obl.fuels D ((2 : Nat) : Measure) -∗
        mupd β d E E (plwp β d J ⊥ i E hl(#1 + #3) Φ))
      ⊢ plwp β d J ⊥ i E hl((if #true then #1 else #2) + #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  iapply tac_lwp_pure trivial Nat.one_pos $$ HT
  iexists D, 2, ∅
  isplitl [HD HF]
  · iframe
    iapply Wit.layers_empty
  iintro HD HF - HT
  iapply H $$ HT HD HF

/-- Errors: no fuel left; no token; no redex; a pure condition that `decide` does not prove. -/
example (Φ : Val → iProp Base GF) (l : Loc) (v w : Val) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D 0 ∗
      plwp β d J ⊥ i E hl(if #true then #1 else #2) Φ ∗
      threadExpr i [] hl(!#l) ∗ plwp β d J ⊥ i E hl(!#l) Φ ∗
      threadExpr i [] hl(&(Exp.ofVal v) = &(Exp.ofVal w)) ∗
      plwp β d J ⊥ i E hl(&(Exp.ofVal v) = &(Exp.ofVal w)) Φ
      ⊢ (plwp β d J ⊥ i E hl(if #true then #1 else #2) Φ ∗ plwp β d J ⊥ i E hl(!#l) Φ) ∗
        plwp β d J ⊥ i E hl(&(Exp.ofVal v) = &(Exp.ofVal w)) Φ := by
  iintro ⟨HT, HD, HF, H, HT₁, H₁, HT₂, H₂⟩
  isplitl [HT HD HF H HT₁ H₁]
  · isplitl [HT HD HF H]
    · fail_if_success lwp_pures
      fail_if_success lwp_pure
      iclear HT
      fail_if_success lwp_pure
      iexact H
    · fail_if_success lwp_pures
      iexact H₁
  · fail_if_success lwp_pures
    iexact H₂

/-- error: lwp_pure: the expression is a value -/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1) ∗ thCarriers i D ∗ Obl.fuels D 2 ⊢ plwp β d J ⊥ i E hl(#1) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_pure

end LantanaTest.HeapLang.Laws

end
