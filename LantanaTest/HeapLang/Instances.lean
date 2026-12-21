/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances

/-! # Tests of HeapLang's notation and instances

Programs written with the notation elaborate (the operators to Iris-Lean's `Exp.binop` and
`Exp.unop`) and print back, the language instance is found, redexes are atomic, and pure steps
are found by instance search.
See `Lantana/HeapLang/Instances.lean`. -/

namespace LantanaTest.HeapLang.Instances

open Lantana Lantana.HeapLang
open Iris.ProgramLogic (Language EctxLanguage EctxItemLanguage EvContext EvContextOps fill)
open Iris.ProgramLogic.Language (Context Atomic PureExec PurePrimStep)
open Iris.ProgramLogic.PrimStep (primStep)

def flagInit : Val := hl_val(λ _, ref(#0))

def flagSet : Val := hl_val(λ x, x ← #1)

def flagWait : Val := hl_val(rec wait x := if ~(!x = #1) then wait x else #1)

/-- A labelled program. -/
def labelled : Exp := hl(label("start", v(&flagInit) #()))

example : Language Exp State Empty Val := inferInstance

example : EctxLanguage Exp (List ECtxItem) State Empty Val := inferInstance

example : (inferInstance : EvContext Exp (List ECtxItem)) = EctxItemLanguage.instEvContext :=
  rfl

example (K : List ECtxItem) : Context (fill (Expr := Exp) K) := inferInstance

example (K : List ECtxItem) (e : Exp) : fill K e = K.foldl (fun e Ki => Ki.fill e) e := rfl

example : (EvContextOps.empty : List ECtxItem) = [] := rfl

example (K₁ K₂ : List ECtxItem) : EvContextOps.comp K₁ K₂ = K₂ ++ K₁ := rfl

example : hl(chooseNat()) = Exp.chooseNat := rfl

example : hl(label("t", #1)) = Exp.label "t" (.ofVal (.lit (.int 1))) := rfl

example : hl(#1 + #2) = Exp.binop .plus hl(#1) hl(#2) := rfl

example : hl(-#1) = Exp.unop .minus hl(#1) := rfl

/-- info: hl((#1 + #2)) : Exp -/
#guard_msgs in
#check Exp.binop .plus hl(#1) hl(#2)

/-- info: hl((-#1)) : Exp -/
#guard_msgs in
#check Exp.unop .minus hl(#1)

example (l : Loc) (i j : Int) : l + i + j = l + (i + j) := loc_add_assoc l i j

example : PureExec True 1 hl(v(λ x, x) #1) hl(#1) := inferInstance

example : PureExec True 1 hl(label("t", #1)) hl(#1) := inferInstance

example : PureExec True 1 hl(if #true then #1 else #2) hl(#1) := inferInstance

example (v1 v2 : Val) (h : v1.compareSafe v2) :
    Relation.Iterate PurePrimStep 1 hl(&v1 = &v2) (Exp.ofVal (.lit (.bool (v1 == v2)))) :=
  PureExec.pureExec h

example : Atomic .StronglyAtomic hl(chooseNat()) := inferInstance

example (t : String) (v : Val) : Atomic .WeaklyAtomic hl(label(&t, &v)) := inferInstance

example (l : Loc) : Atomic .StronglyAtomic hl(!#l) := inferInstance

example (σ : State) : BaseStep hl(chooseNat()) σ hl(#(5 : Nat)) σ [] := .chooseNatS 5 σ

example (σ : State) :
    primStep (hl(label("t", chooseNat())), σ) [] (hl(label("t", #(3 : Nat))), σ, []) :=
  Iris.ProgramLogic.BaseStep.ContextStep.ofBaseStep [ECtxItem.label "t"] (.chooseNatS 3 σ)

example (σ : State) (e : Exp) :
    primStep (hl(fork(&e)), σ) [] (hl(#()), σ, [e]) :=
  EctxLanguage.primStep_of_baseStep (.forkS e σ)

example (σ : State) (e : Exp) :
    ThreadExprSat 1 [ECtxItem.label "t"] e σ [hl(#()), hl(label("t", &e))] :=
  threadExprSat_iff.mpr rfl

end LantanaTest.HeapLang.Instances
