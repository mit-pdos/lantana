/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import LantanaTest.HeapLang.State

/-! # Tests of HeapLang's primitive laws

At the closed base of `LantanaTest/HeapLang/State.lean`, each law applied once by `iapply`: the
token along a pure step, a pure step paid from the bill, the heap laws with the bill and the
witnesses (a load at the discarded fraction, in an evaluation context), fork with the
obligations it moves, and `chooseNat` under a declaration of fair choices; the context of a
thread that steps is determined by its expression. See `Lantana/HeapLang/PrimitiveLaws.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.PrimitiveLaws

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open LantanaTest.HeapLang.State (Base)
open Iris.ProgramLogic (EctxLanguage fill)
open Lantana.Fairness.FairnessAssumption (CounterMove)
open Ordinals (Ordinal)

/-- Fair choice `n` is the `chooseNat` of thread `n + 1`, granted when the result is `0`: thread
`0` has no fair choice, thread `1` has the one choice `0`. -/
local instance succGranted : FairChoices Nat := ⟨fun n => ⟨n + 1, (· = 0)⟩⟩

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Val} {r g : LConf Base GF Exp Val → iProp Base GF}
  {i : ThreadId} {E : NSet Name} {C : List ECtxItem} {D R : OblIds} {Φ : Val → iProp Base GF}

/-! ## The token and the state interpretation -/

/-- `exits v @ i` is the token of thread `i` at the value `v`. -/
example (v : Val) : (exits v @ i : iProp Base GF) = threadExpr i [] (Exp.ofVal v) := rfl

/-- The token follows a pure step, by instance search. -/
example : PureExecSI (fun i e => (threadExpr i C e : iProp Base GF)) i := inferInstance

/-- The token is the thread's expression in the pool of the state interpretation. -/
example (σ : State) (tp : ThreadPool Exp) (e : Exp) :
    stateInterp σ [] tp ∗ threadExpr i C e ⊢@{iProp Base GF} ⌜tp[i]? = some (fill C e)⌝ := by
  iintro ⟨Hσ, HT⟩
  iapply threadExpr_read $$ Hσ HT

/-! ## A pure step

The bill pays one unit of fuel, the witnesses get their credits, and the reduct continues at the
guarded hypotheses. -/

example :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i D ∗ Obl.fuels D (1 : Nat) ∗
      Wit.layers R ∗
      (threadExpr i C hl(#1) -∗ thCarriers i D -∗ Wit.creds R -∗
        mupd β d E E (glwp β d J g g i E hl(#1) Φ))
      ⊢ glwp β d J r g i E hl(if #true then #1 else #2) Φ :=
  glwp_pure_step 1 Nat.one_pos trivial

/-! ## The heap -/

/-- Allocation, then the value. -/
example (v : Val) :
    threadExpr i C hl(ref(v(&v))) ∗ stepPre i D R ⊢
      glwp β d J r g i E hl(ref(v(&v)))
        (fun w => iprop(∃ l : Loc, ⌜w = hl_val(#l)⌝ ∗ stepPost i D R ∗ l ↦ v)) := by
  iintro H
  iapply glwp_alloc v $$ H
  iintro %l ⟨-, Hpost, Hl⟩
  iexists l
  iframe
  ipureintro
  rfl

/-- Free: the points-to holds `none` after. -/
example (l : Loc) (v : Val) :
    threadExpr i C hl(free(#l)) ∗ stepPre i D R ∗ l ↦ v ⊢
      glwp β d J r g i E hl(free(#l))
        (fun _ => iprop(stepPost i D R ∗ pointsTo l (DFrac.own 1) (none : Option Val))) := by
  iintro H
  iapply glwp_free l v $$ H
  iintro ⟨-, Hpost, Hl⟩
  iframe

/-- A load at the discarded fraction, in the evaluation context `K`: `glwp_bind` and
`threadExpr_fill` move the context from the expression to the token and back. -/
example (K : List ECtxItem) (l : Loc) (v : Val) :
    threadExpr i C (fill K hl(!#l)) ∗ stepPre i D R ∗ l ↦□ v ∗
      (threadExpr i C (fill K (Exp.ofVal v)) -∗ stepPost i D R -∗
        glwp β d J r g i E (fill K (Exp.ofVal v)) Φ)
      ⊢ glwp β d J r g i E (fill K hl(!#l)) Φ := by
  iintro ⟨HT, Hpre, #Hl, HΦ⟩
  iapply glwp_bind K
  ihave HT := (threadExpr_fill i C K _).mp $$ HT
  iapply glwp_load l DFrac.discard v $$ [HT Hpre]
  · iframe HT Hpre Hl
  iintro ⟨HT, Hpost, -⟩
  ihave HT := (threadExpr_fill i C K _).mpr $$ HT
  iapply HΦ $$ HT Hpost

/-- A store. -/
example (l : Loc) (v w : Val) :
    threadExpr i C hl(#l ← v(&w)) ∗ stepPre i D R ∗ l ↦ v ⊢
      glwp β d J r g i E hl(#l ← v(&w)) (fun _ => iprop(stepPost i D R ∗ l ↦ w)) := by
  iintro H
  iapply glwp_store l v w $$ H
  iintro ⟨-, Hpost, Hl⟩
  iframe

/-- An exchange returns the old value. -/
example (l : Loc) (v w : Val) :
    threadExpr i C hl(xchg(#l, v(&w))) ∗ stepPre i D R ∗ l ↦ v ⊢
      glwp β d J r g i E hl(xchg(#l, v(&w)))
        (fun u => iprop(⌜u = v⌝ ∗ stepPost i D R ∗ l ↦ w)) := by
  iintro H
  iapply glwp_xchg l v w $$ H
  iintro ⟨-, Hpost, Hl⟩
  iframe
  ipureintro
  rfl

/-- A compare-and-exchange that fails, at a fraction of the location. -/
example (l : Loc) (q : Qp) (n : Int) :
    threadExpr i C hl(cmpXchg(#l, #(n + 1 : Int), #0)) ∗ stepPre i D R ∗ l ↦{.own q} hl_val(#n) ⊢
      glwp β d J r g i E hl(cmpXchg(#l, #(n + 1 : Int), #0))
        (fun u => iprop(⌜u = hl_val((#n, #false))⌝ ∗ stepPost i D R ∗
          l ↦{.own q} hl_val(#n))) := by
  iintro H
  iapply glwp_cmpXchg_fail l (.own q) hl_val(#n) hl_val(#(n + 1 : Int)) hl_val(#0)
    (by simp; omega) (by simp [Val.compareSafe, Val.isUnboxed, BaseLit.isUnboxed]) $$ H
  iintro ⟨-, Hpost, Hl⟩
  iframe
  ipureintro
  rfl

/-- A compare-and-exchange that succeeds. -/
example (l : Loc) (n : Int) :
    threadExpr i C hl(cmpXchg(#l, #n, #0)) ∗ stepPre i D R ∗ l ↦ hl_val(#n) ⊢
      glwp β d J r g i E hl(cmpXchg(#l, #n, #0))
        (fun u => iprop(⌜u = hl_val((#n, #true))⌝ ∗ stepPost i D R ∗ l ↦ hl_val(#0))) := by
  iintro H
  iapply glwp_cmpXchg_suc l hl_val(#n) hl_val(#n) hl_val(#0) rfl
    (by simp [Val.compareSafe, Val.isUnboxed, BaseLit.isUnboxed]) $$ H
  iintro ⟨-, Hpost, Hl⟩
  iframe
  ipureintro
  rfl

/-- A fetch-and-add. -/
example (l : Loc) (n : Int) :
    threadExpr i C hl(faa(#l, #1)) ∗ stepPre i D R ∗ l ↦ hl_val(#n) ⊢
      glwp β d J r g i E hl(faa(#l, #1))
        (fun u => iprop(⌜u = hl_val(#n)⌝ ∗ stepPost i D R ∗ l ↦ hl_val(#(n + 1 : Int)))) := by
  iintro H
  iapply glwp_faa l n 1 $$ H
  iintro ⟨-, Hpost, Hl⟩
  iframe
  ipureintro
  rfl

/-! ## Fork

The children `K` of the thread move below the forked thread and into its bill, with one unit of
fuel each; the forked thread runs at the guarded hypotheses. -/

example (K : OblIds) (P : iProp Base GF) (e : Exp) (hK : K ⊆ D) :
    threadExpr i C hl(fork(&e)) ∗ stepPre i D R ∗ thKids i D ∗ Obl.fuels K 1 ∗ P ∗
      (threadExpr i C hl(#()) ∗ stepPost i (D \ K) R ∗ thKids i (D \ K) -∗ Φ hl_val(#())) ∗
      (∀ j, threadExpr j [] e ∗ thActive j ∗ thKids j K ∗ thCarriers j K ∗ P -∗
        glwp β d J g g j ⊤ e (lwp.liftTerm j fun _ _ => iprop(True)))
      ⊢ glwp β d J r g i E hl(fork(&e)) Φ := by
  iintro ⟨HT, Hpre, HK, HF, HP, HΦ, Hfork⟩
  iapply glwp_fork K P e hK $$ Hfork [HT Hpre HK HF HP] HΦ
  iframe

/-- The rule of the forest that a fork applies. -/
example (K X : OblIds) (j : ThreadId) (hX : X ⊆ K) :
    thKids i K ∗ thKids j ∅ ∗ thCarriers j ∅ ∗ Obl.fuels X 1 ⊢@{iProp Base GF}
      mupd β d E E iprop(⌜X ## ∅⌝ ∗ thKids i (K \ X) ∗ thKids j (X ∪ ∅) ∗
        thCarriers j (X ∪ ∅)) := by
  iintro ⟨Hi, Hj, HB, HF⟩
  iapply Obl.move_thread_set E (.thread i) j K ∅ ∅ X hX $$ Hi Hj HB HF

/-! ## `chooseNat` under the declaration `succGranted`

By a thread with the counts of its choices and witnesses; by thread `0`, which has no fair
choice; by thread `1` with the count of its choice and a witness, or with the count alone. -/

example (c : FunMap Nat Nat) (Rf : FairWitIds) (hc : ∀ f, f + 1 = i → (c f).isSome) :
    ⊢ threadExpr i C hl(chooseNat()) ∗ stepPre i D R ∗ Fair.counts c ∗ Fair.witnesses Rf -∗
      (∀ n : Nat, threadExpr i C hl(#(n : Int)) ∗ stepPost i D R ∗
          (∃ mv : Nat → CounterMove, ⌜FairChoices.MovesAt i n mv⌝ ∗
            Fair.counts (fun f => (c f).map (· + (mv f).grants)) ∗ Fair.outcomes mv Rf) -∗
        Φ hl_val(#(n : Int))) -∗
      glwp β d J r g i E hl(chooseNat()) Φ :=
  glwp_chooseNat_counts c Rf hc

example :
    threadExpr 0 C hl(chooseNat()) ∗ stepPre 0 D R ⊢
      glwp β d J r g 0 E hl(chooseNat()) (fun _ => iprop(stepPost 0 D R)) := by
  iintro H
  iapply glwp_chooseNat (fun f h => Nat.succ_ne_zero f h) $$ H
  iintro %n ⟨-, Hpost⟩
  iexact Hpost

example {e : Nat} {k : FairWitId} :
    threadExpr 1 C hl(chooseNat()) ∗ stepPre 1 D R ∗ Fair.count 0 e ∗ Fair.wit k 0 e ⊢
      glwp β d J r g 1 E hl(chooseNat()) (fun u => iprop(∃ n : Nat, ⌜u = hl_val(#(n : Int))⌝ ∗
        (⌜n = 0⌝ ∗ Fair.count 0 (e + 1) ∨ ⌜n ≠ 0⌝ ∗ Fair.count 0 e ∗ Fair.cred k 1))) := by
  iintro H
  iapply glwp_chooseNat_fair rfl (fun f h => Nat.succ.inj h) $$ H
  iintro %n ⟨-, -, Hn⟩
  iexists n
  iframe Hn
  ipureintro
  rfl

example {e : Nat} :
    threadExpr 1 C hl(chooseNat()) ∗ stepPre 1 D R ∗ Fair.count 0 e ⊢
      glwp β d J r g 1 E hl(chooseNat()) (fun u => iprop(∃ n : Nat, ⌜u = hl_val(#(n : Int))⌝ ∗
        (⌜n = 0⌝ ∗ Fair.count 0 (e + 1) ∨ ⌜n ≠ 0⌝ ∗ Fair.count 0 e))) := by
  iintro H
  iapply glwp_chooseNat_count rfl (fun f h => Nat.succ.inj h) $$ H
  iintro %n ⟨-, -, Hn⟩
  iexists n
  iframe Hn
  ipureintro
  rfl

/-! ## Contexts determined by a step

The context of a thread that can step is determined by its expression, also for `chooseNat`: a
redex has one context in an expression. -/

example (tp : ThreadPool Exp) (K : List ECtxItem) (σ : State) (n : Nat)
    (hK : tp[i]? = some (fill K .chooseNat)) (hC : tp[i]? = some (fill C .chooseNat)) : C = K :=
  ctx_eq_of_primStep (EctxLanguage.primStep_of_baseStep (obs := []) (.chooseNatS n σ)) hC hK

example (tp : ThreadPool Exp) (K : List ECtxItem) (σ : State) (n : Nat)
    (hK : tp[i]? = some (fill K .chooseNat)) :
    threadMapAuth tp ∗ threadExpr i C .chooseNat ⊢@{iProp Base GF} ⌜C = K⌝ :=
  threadExpr_ctx tp i C K _ hK (EctxLanguage.primStep_of_baseStep (obs := []) (.chooseNatS n σ))

end LantanaTest.HeapLang.PrimitiveLaws
