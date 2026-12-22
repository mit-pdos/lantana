/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticsHeap
public import LantanaTest.HeapLang.Tactics
public import LantanaTest.HeapLang.State

/-! # Tests of HeapLang's tactics of the heap, fork, calls and values

At the closed base of `LantanaTest/HeapLang/Tactics.lean`: one example for each tactic of
`Lantana/HeapLang/TacticsHeap.lean` (the reads at the whole points-to, at a fraction and at a
discarded one; the writes; allocation; fork; a specification applied at a subexpression, a rule
for `plwp` and an operation given by triples; the values; the named pure steps, the operations
of the general instances included); each refusal, pinned by its message; and two proofs that
applied the heap laws by `iapply`, written with the tactics. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.TacticsHeap

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open Iris.ProgramLogic (fill)
open LantanaTest.HeapLang.Tactics (Base readSpec)
open Ordinals (Ordinal)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Val} {r g : LConf Base GF Exp Val → iProp Base GF}
  {i : ThreadId} {E : NSet Name} {C : List ECtxItem} {D : OblIds}

/-! ## Reads -/

/-- A load in a context: the points-to, the bill, the rest of the fuel and the token at the new
expression come back under their names, at `g g`. -/
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l + #1) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ thCarriers i D -∗ Obl.fuels D 1 -∗ l ↦ v -∗
        glwp β d J g g i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ glwp β d J r g i E hl(!#l + #1) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_load
  iapply H $$ HT HD HF Hl

/-- A load at a fraction, after the pure steps before it. -/
example (l : Loc) (q : Qp) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, !x) #l) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦{.own q} v ∗
      (threadExpr i C (Exp.ofVal v) -∗ l ↦{.own q} v -∗ glwp β d J g g i E (Exp.ofVal v) Φ)
      ⊢ glwp β d J r g i E hl(v(λ x, !x) #l) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_load
  iapply H $$ HT Hl

/-- A load at a discarded points-to, in the intuitionistic context, where it stays. -/
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦□ v ∗
      (l ↦□ v -∗ threadExpr i C (Exp.ofVal v) -∗ Φ v)
      ⊢ glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, HD, HF, #Hl, H⟩
  lwp_load
  lwp_value
  imodintro
  iapply H $$ Hl HT

/-- A failing compare-and-exchange reads at any fraction; the inequality is proved by
`decide`. -/
example (l : Loc) (q : Qp) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(cmpXchg(#l, #1, #2)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      l ↦{.own q} hl_val(#0) ∗
      (threadExpr i C hl(v((#0, #false))) -∗ l ↦{.own q} hl_val(#0) -∗ Φ hl_val((#0, #false)))
      ⊢ glwp β d J r g i E hl(cmpXchg(#l, #1, #2)) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_cmpxchg_fail
  lwp_value
  imodintro
  iapply H $$ HT Hl

/-- The side conditions that are not proved are left as goals, after the main goal. -/
example (l : Loc) (v w : Val) (hne : v ≠ w) (hv : v.isUnboxed) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(cmpXchg(#l, &(Exp.ofVal w), #2)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ∗
      (threadExpr i C hl(v((&v, #false))) -∗ Φ hl_val((&v, #false)))
      ⊢ glwp β d J r g i E hl(cmpXchg(#l, &(Exp.ofVal w), #2)) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_cmpxchg_fail
  · lwp_value
    imodintro
    iapply H $$ HT
  · simp [Val.compareSafe, hv]

/-! ## Writes -/

/-- A store: the whole points-to comes back with the new value. -/
example (l : Loc) (v w : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#l ← v(&w)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ∗
      (threadExpr i C hl(#()) -∗ l ↦ w -∗ Φ hl_val(#()))
      ⊢ glwp β d J r g i E hl(#l ← v(&w)) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_store
  lwp_value
  imodintro
  iapply H $$ HT Hl

/-- A store of a literal written as a sum, bound by a pattern with a hole. -/
example (l : Loc) (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#l ← #(n + 1); #0) ∗ thCarriers i D ∗ Obl.fuels D 3 ∗ l ↦ hl_val(#n) ∗
      (threadExpr i C hl(#0) -∗ l ↦ hl_val(#(n + 1)) -∗ Φ hl_val(#0))
      ⊢ glwp β d J r g i E hl(#l ← #(n + 1); #0) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_bind hl(#l ← _)
  lwp_store
  lwp_value
  lwp_pures
  lwp_value
  imodintro
  iapply H $$ HT Hl

/-- An exchange returns the old value. -/
example (l : Loc) (v w : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(xchg(#l, v(&w))) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ∗
      (threadExpr i C (Exp.ofVal v) -∗ l ↦ w -∗ Φ v)
      ⊢ glwp β d J r g i E hl(xchg(#l, v(&w))) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_xchg
  lwp_value
  imodintro
  iapply H $$ HT Hl

/-- A fetch-and-add on an integer. -/
example (l : Loc) (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(faa(#l, #2)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ hl_val(#n) ∗
      (threadExpr i C hl(#n) -∗ l ↦ hl_val(#(n + 2)) -∗ Φ hl_val(#n))
      ⊢ glwp β d J r g i E hl(faa(#l, #2)) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_faa
  lwp_value
  imodintro
  iapply H $$ HT Hl

/-- A free leaves the points-to of a freed location. -/
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(free(#l)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ∗
      (threadExpr i C hl(#()) -∗ pointsTo l (DFrac.own 1) (none : Option Val) -∗ Φ hl_val(#()))
      ⊢ glwp β d J r g i E hl(free(#l)) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_free
  lwp_value
  imodintro
  iapply H $$ HT Hl

/-- A successful compare-and-exchange; the equality and the safety are proved by `decide`. -/
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(cmpXchg(#l, #1, #2)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ hl_val(#1) ∗
      (threadExpr i C hl(v((#1, #true))) -∗ l ↦ hl_val(#2) -∗ Φ hl_val((#1, #true)))
      ⊢ glwp β d J r g i E hl(cmpXchg(#l, #1, #2)) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_cmpxchg_suc
  lwp_value
  imodintro
  iapply H $$ HT Hl

/-! ## A step that observes a witness -/

/-- A load in a context that observes the witness `k`: its layer is given, and its credit, or
`k` discharged, comes back under the name of the pattern. -/
example (l : Loc) (v : Val) (k : OblId) (ℓ : Layer) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l + #1) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦ v ∗ Wit.layer k ℓ ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ Obl.fuels D 1 -∗
        (Wit.cred k 1 ∨ Obl.discharged k) -∗ glwp β d J g g i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ glwp β d J r g i E hl(!#l + #1) Φ := by
  iintro ⟨HT, HD, HF, Hl, #Wk, H⟩
  lwp_load $$ Wk with Hc
  iapply H $$ HT HF Hc

/-- A store that observes the witness `k`, its credit taken apart by the pattern. -/
example (l : Loc) (v w : Val) (k : OblId) (ℓ : Layer) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#l ← v(&w)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ∗ Wit.layer k ℓ ∗
      (Wit.cred k 1 -∗ Φ hl_val(#())) ∗ (Obl.discharged k -∗ Φ hl_val(#()))
      ⊢ glwp β d J r g i E hl(#l ← v(&w)) Φ := by
  iintro ⟨HT, HD, HF, Hl, #Wk, Hc, Hd⟩
  lwp_store $$ Wk with (Hk | #Hk)
  · lwp_value
    imodintro
    iapply Hc $$ Hk
  · lwp_value
    imodintro
    iapply Hd $$ Hk

/-! ## Allocation -/

/-- `ref(v)` gives a fresh location, here loaded at once. -/
example (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!ref(v(&v))) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (∀ l : Loc, threadExpr i C (Exp.ofVal v) -∗ l ↦ v -∗ Φ v)
      ⊢ glwp β d J r g i E hl(!ref(v(&v))) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_alloc l with Hl
  lwp_load
  lwp_value
  imodintro
  iapply H $$ %l HT Hl

/-- Without a name, the points-to is anonymous. -/
example (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(ref(v(&v))) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      (∀ l : Loc, threadExpr i C hl(#l) -∗ Φ hl_val(#l))
      ⊢ glwp β d J r g i E hl(ref(v(&v))) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_alloc l
  lwp_value
  imodintro
  iapply H $$ %l HT

/-! ## Fork -/

/-- The children `K` move to the forked thread, with the hypothesis `HP`; the first goal is the
forked thread, the second the rest of the program. -/
example (K : OblIds) (hK : K ⊆ D) (P : iProp Base GF) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(fork(#1); #2) ∗ thCarriers i D ∗ Obl.fuels D 3 ∗ thKids i D ∗
      Obl.fuels K 1 ∗ P ∗
      (P -∗ ∀ j : ThreadId, threadExpr j [] hl(#1) -∗ thActive j -∗ thKids j K -∗
        thCarriers j K -∗ glwp β d J g g j ⊤ hl(#1) (lwp.liftTerm j fun _ _ => iprop(True))) ∗
      (threadExpr i C hl(#(); #2) -∗ thCarriers i (D \ K) -∗ thKids i (D \ K) -∗
        glwp β d J g g i E hl(#(); #2) Φ)
      ⊢ glwp β d J r g i E hl(fork(#1); #2) Φ := by
  iintro ⟨HT, HD, HF, HK, HFK, HP, Hj, H⟩
  lwp_fork K $$ [HP Hj]
  · iintro %j
    iapply Hj $$ HP
  · iapply H $$ HT HD HK

/-- `K ⊆ D` not proved is left as the goal `hK`. -/
example (K : OblIds) (hKD : K = D) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(fork(#1)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ thKids i D ∗
      Obl.fuels K 1 ∗
      (□ ∀ j : ThreadId, threadExpr j [] hl(#1) -∗ thActive j -∗ thKids j K -∗
        thCarriers j K -∗ glwp β d J g g j ⊤ hl(#1) (lwp.liftTerm j fun _ _ => iprop(True))) ∗
      (threadExpr i C hl(#()) -∗ Φ hl_val(#()))
      ⊢ glwp β d J r g i E hl(fork(#1)) Φ := by
  iintro ⟨HT, HD, HF, HK, HFK, #Hj, H⟩
  lwp_fork K
  · iexact Hj
  · lwp_value
    imodintro
    iapply H $$ HT
  · rw [hKD]

/-- `K ⊆ D` that `simp` rewrites and does not prove is left as the goal `hK` too. -/
example (k kr kc : OblId) (hne : k ≠ kc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(fork(#1)) ∗ thCarriers i ((({kr, kc} : OblIds).insert k).erase kc) ∗
      Obl.fuels ((({kr, kc} : OblIds).insert k).erase kc) 1 ∗
      thKids i ((({kr, kc} : OblIds).insert k).erase kc) ∗ Obl.fuels ({k} : OblIds) 1 ∗
      (□ ∀ j : ThreadId, threadExpr j [] hl(#1) -∗ thActive j -∗ thKids j {k} -∗
        thCarriers j {k} -∗ glwp β d J g g j ⊤ hl(#1) (lwp.liftTerm j fun _ _ => iprop(True))) ∗
      (threadExpr i C hl(#()) -∗ Φ hl_val(#()))
      ⊢ glwp β d J r g i E hl(fork(#1)) Φ := by
  iintro ⟨HT, HD, HF, HK, HFK, #Hj, H⟩
  lwp_fork {k}
  · iexact Hj
  · lwp_value
    imodintro
    iapply H $$ HT
  · intro z hz
    simp only [OblIds.mem_erase, OblIds.mem_insert, Iris.Std.LawfulSet.mem_singleton] at hz ⊢
    exact ⟨hz ▸ hne, .inl hz⟩

/-! ## Applying a specification -/

/-- A load at the token of any context `C'`. -/
theorem load_spec (l : Loc) (v : Val) {C' : List ECtxItem} (Ψ : Val → iProp Base GF) :
    threadExpr i C' hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ⊢
      (threadExpr i C' (Exp.ofVal v) -∗ thCarriers i D -∗ l ↦ v -∗ Ψ v) -∗
        glwp β d J r g i E hl(!#l) Ψ := by
  iintro ⟨HT, HD, HF, Hl⟩ H
  lwp_load
  lwp_value
  imodintro
  iapply H $$ HT HD Hl

/-- The specification at a subexpression, bound first; at `r = ⊥` the continuation is at `g g`,
and the token is in step with it again. -/
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l + #1) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ thCarriers i D -∗ l ↦ v -∗
        glwp β d J g g i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ glwp β d J ⊥ g i E hl(!#l + #1) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_apply load_spec l v $$ [$HT $HD $HF $Hl] with HT HD Hl
  iapply H $$ HT HD Hl

/-- After the pure steps that the goal takes until it applies, one unit of fuel each. -/
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(let x := #l; !x + #1) ∗ thCarriers i D ∗ Obl.fuels D 3 ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ thCarriers i D -∗ l ↦ v -∗
        glwp β d J g g i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ glwp β d J ⊥ g i E hl(let x := #l; !x + #1) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_smart_apply load_spec l v $$ [$HT $HD $HF $Hl] with HT HD Hl
  iapply H $$ HT HD Hl

/-- A rule stated for `plwp` applies at the hypotheses `r g`. -/
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF)
    (hspec : threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ∗
      (threadExpr i C (Exp.ofVal v) -∗ Φ v) ⊢ plwp β d J ⊥ i E hl(!#l) Φ) :
    threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ∗
      (threadExpr i C (Exp.ofVal v) -∗ Φ v)
      ⊢ glwp β d J r g i E hl(!#l) Φ := by
  iintro H
  lwp_apply hspec $$ H

/-- An operation given by triples, called in a context. -/
example (f : Val) (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(&f) #l + #1) ∗ thCarriers i ∅ ∗ l ↦ hl_val(#3) ∗
      (threadExpr i C hl(#4) -∗ Φ hl_val(#4))
      ⊢ plwp β d (readSpec f ∪ J) ⊥ i E hl(v(&f) #l + #1) Φ := by
  iintro ⟨HT, HD, Hl, HΦ⟩
  ihave HF : Obl.fuels ∅ 1 $$ []
  · iapply Obl.fuels_empty
  lwp_apply LCallSpec.glwp_call_triples LCallSpec.le_union_left (l, hl_val(#3), _)
    Iris.Std.LawfulSet.empty_subset rfl
  isplitl [HT HD Hl]
  · iframe
  iintro %w ⟨%hw, HT, HD, Hl⟩
  subst hw
  lwp_expr_simp
  lwp_binop
  lwp_value
  imodintro
  iapply HΦ $$ HT

/-- A function named by a definition. -/
def twice : Val := hl_val(rec f x := x + x)

/-- A specification that names `twice` applies where the goal has its closure, unfolded: the
closure is folded back first. -/
example (h : Val) (Φ : Val → iProp Base GF)
    (hspec : ⊢ threadExpr i C hl(v(&h) v(&twice)) ∗ (threadExpr i C hl(#1) -∗ Φ hl_val(#1)) -∗
      glwp β d J r g i E hl(v(&h) v(&twice)) Φ) :
    threadExpr i C hl(v(&h) v(&twice)) ∗ (threadExpr i C hl(#1) -∗ Φ hl_val(#1)) ⊢
      glwp β d J r g i E hl(v(&h) v(&twice)) Φ := by
  iintro ⟨HT, HΦ⟩
  unfold twice
  lwp_apply hspec $$ [$HΦ]

/-! ## Values -/

/-- The postcondition under the model update. -/
example (Φ : Val → iProp Base GF) :
    Φ hl_val(#1) ⊢ glwp β d J r g i E hl(#1) Φ := by
  iintro H
  lwp_value
  imodintro
  iexact H

/-- A postcondition that eliminates the model update is left as it is. -/
example (Ψ : Val → iProp Base GF) :
    glwp β d J r g i E hl(#2) Ψ ⊢
      glwp β d J r g i E hl(#1) fun _ => glwp β d J r g i E hl(#2) Ψ := by
  iintro H
  lwp_value
  iexact H

/-- `lwp_finish` computes the expression, and at a value leaves the postcondition. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C (fill [.binOpL .plus hl_val(#2)] hl(#1)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      (threadExpr i C hl(#3) -∗ Φ hl_val(#3))
      ⊢ glwp β d J r g i E (fill [.binOpL .plus hl_val(#2)] hl(#1)) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_finish
  lwp_binop
  lwp_finish
  imodintro
  iapply H $$ HT

/-! ## The named pure steps -/

/-- A counter by name. -/
def counter : Val := hl_val(rec loop x := loop (x + #1))

/-- `lwp_rec` unfolds the name to find the call, and keeps it in the body. -/
example (n : Int) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(&counter) #n) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(v(&counter) #(n + 1)) -∗
        glwp β d J g g i E hl(v(&counter) #(n + 1)) Φ)
      ⊢ glwp β d J r g i E hl(v(&counter) #n) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_rec
  lwp_binop
  iapply H $$ HT

/-- `lwp_lam`, `lwp_unop`: a function of no name, then a negation. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, ~x) #true) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#false) -∗ Φ hl_val(#false))
      ⊢ glwp β d J r g i E hl(v(λ x, ~x) #true) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_lam
  lwp_unop
  lwp_value
  imodintro
  iapply H $$ HT

/-- `lwp_let`, `lwp_pair`. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(let x := #1; (x, x)) ∗ thCarriers i D ∗ Obl.fuels D 3 ∗
      (threadExpr i C hl(v((#1, #1))) -∗ Φ hl_val((#1, #1)))
      ⊢ glwp β d J r g i E hl(let x := #1; (x, x)) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_let
  lwp_pair
  lwp_value
  imodintro
  iapply H $$ HT

/-- `lwp_seq`, `lwp_pair`, `lwp_proj`. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1; fst((#2, #3))) ∗ thCarriers i D ∗ Obl.fuels D 4 ∗
      (threadExpr i C hl(#2) -∗ Φ hl_val(#2))
      ⊢ glwp β d J r g i E hl(#1; fst((#2, #3))) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_seq
  lwp_pair
  lwp_proj
  lwp_value
  imodintro
  iapply H $$ HT

/-- `lwp_inj`, `lwp_match` (`lwp_case`, `lwp_closure` and the call), `lwp_op`. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(match injr(#5) with | injl(x) => x | injr(y) => y + #1) ∗ thCarriers i D ∗
      Obl.fuels D 5 ∗ (threadExpr i C hl(#6) -∗ Φ hl_val(#6))
      ⊢ glwp β d J r g i E hl(match injr(#5) with | injl(x) => x | injr(y) => y + #1) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_inj
  lwp_match
  lwp_op
  lwp_value
  imodintro
  iapply H $$ HT

/-- `lwp_if`, `lwp_if_true`, `lwp_if_false`. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then (if #false then #1 else (if #true then #2 else #3)) else #4) ∗
      thCarriers i D ∗ Obl.fuels D 3 ∗ (threadExpr i C hl(#2) -∗ Φ hl_val(#2))
      ⊢ glwp β d J r g i E
          hl(if #true then (if #false then #1 else (if #true then #2 else #3)) else #4) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_if_true
  lwp_if_false
  lwp_if
  lwp_value
  imodintro
  iapply H $$ HT

/-- The operations of the general instances: a product, a division, a product of a symbolic
integer, a disjunction of booleans, an offset of a location and a negation. -/
example (n : Int) (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl((#6 * #7, #7 / #2, #n * #2, #true ||| #false, #l +ₗ #1, -#3)) ∗
      thCarriers i D ∗ Obl.fuels D 11 ∗
      (threadExpr i C
          hl(v((#42, #3, #(n * 2), #true, #(l + (1 : Int)), #(-3 : Int)))) -∗
        Φ hl_val((#42, #3, #(n * 2), #true, #(l + (1 : Int)), #(-3 : Int))))
      ⊢ glwp β d J r g i E hl((#6 * #7, #7 / #2, #n * #2, #true ||| #false, #l +ₗ #1, -#3)) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  lwp_value
  imodintro
  iapply H $$ HT

/-! ## `chooseNat`

`lwp_choose` by a thread with no fair choice, at the base of these tests, whose index of fair
choices is empty; by the thread of a fair choice, with a witness or with the count alone, at the
base of `LantanaTest/HeapLang/State.lean`, whose fair choice `n` is the `chooseNat` of thread
`n + 1`, granted at `0`. -/

/-- In a context, after the pure step before it: the token, the bill and the rest of the fuel
come back under their names, the number chosen under `%n`. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl((if #true then chooseNat() else #0) + #1) ∗ thCarriers i D ∗
      Obl.fuels D 4 ∗
      (∀ n : Nat, threadExpr i C hl(#(n + 1 : Int)) -∗ thCarriers i D -∗ Obl.fuels D 1 -∗
        Φ hl_val(#(n + 1 : Int)))
      ⊢ glwp β d J r g i E hl((if #true then chooseNat() else #0) + #1) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_choose glwp_chooseNat nofun with %n
  lwp_pures
  lwp_value
  imodintro
  iapply H $$ %n HT HD HF

-- A pattern for what the law gives is refused when it gives nothing.
/-- error: lwp_choose: the law gives nothing beside the token and the bill: `with %n` -/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(chooseNat()) ∗ thCarriers i D ∗ Obl.fuels D 1 ⊢
      glwp β d J r g i E hl(chooseNat()) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_choose glwp_chooseNat nofun with %n H

-- No `chooseNat()` in evaluation position.
/-- error: lwp_choose: no chooseNat() in
  hl(!#l) -/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ⊢
      glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_choose glwp_chooseNat nofun with %n

section Fair

variable {d : Label Ordinal.{2} State.Base GF U → iProp State.Base GF}
  {J : LCallSpec State.Base GF Exp Val} {r g : LConf State.Base GF Exp Val → iProp State.Base GF}

/-- Fair choice `n` is the `chooseNat` of thread `n + 1`, granted when the result is `0`. -/
local instance succGranted : FairChoices Nat := ⟨fun n => ⟨n + 1, (· = 0)⟩⟩

/-- Thread `1`'s only fair choice is `0`. -/
theorem choice_one (f : Nat) (h : (FairChoices.choice f).thread = 1) : f = 0 := by
  simpa [FairChoices.choice] using h

/-- With the count of the choice and a witness: what the law gives beside the token and the bill
under the pattern. -/
example {e : Nat} {k : FairWitId} (Φ : Val → iProp State.Base GF) :
    threadExpr 1 C hl(chooseNat()) ∗ thCarriers 1 D ∗ Obl.fuels D 1 ∗ Fair.count 0 e ∗
      Fair.wit k 0 e ∗
      (Fair.count 0 (e + 1) -∗ Φ hl_val(#0)) ∗
      (∀ n : Nat, ⌜n ≠ 0⌝ -∗ Fair.cred k 1 -∗ Φ hl_val(#(n : Int)))
      ⊢ glwp β d J r g 1 E hl(chooseNat()) Φ := by
  iintro ⟨HT, HD, HF, Hc, #Hw, H0, Hn⟩
  lwp_choose glwp_chooseNat_fair (i := 1) (k := k) rfl choice_one $$ [$Hc $Hw] with
    %n (⟨%hn, Hc⟩ | ⟨%hn, -, Hcr⟩)
  · cases hn
    iapply H0 $$ Hc
  · iapply Hn $$ %n %hn Hcr

/-- With the count alone. -/
example {e : Nat} (Φ : Val → iProp State.Base GF) :
    threadExpr 1 C hl(chooseNat()) ∗ thCarriers 1 D ∗ Obl.fuels D 1 ∗ Fair.count 0 e ∗
      (Fair.count 0 (e + 1) -∗ Φ hl_val(#0)) ∗
      (∀ n : Nat, ⌜n ≠ 0⌝ -∗ Fair.count 0 e -∗ Φ hl_val(#(n : Int)))
      ⊢ glwp β d J r g 1 E hl(chooseNat()) Φ := by
  iintro ⟨HT, HD, HF, Hc, H0, Hn⟩
  lwp_choose glwp_chooseNat_count (i := 1) rfl choice_one $$ [$Hc] with
    %n (⟨%hn, Hc⟩ | ⟨%hn, Hc⟩)
  · cases hn
    iapply H0 $$ Hc
  · iapply Hn $$ %n %hn Hc

-- The pattern of what the law gives is required.
/-- error: lwp_choose: the law gives something beside the token and the bill: name it,
`with %n pat` -/
#guard_msgs (whitespace := lax) in
example {e : Nat} (Φ : Val → iProp State.Base GF) :
    threadExpr 1 C hl(chooseNat()) ∗ thCarriers 1 D ∗ Obl.fuels D 1 ∗ Fair.count 0 e
      ⊢ glwp β d J r g 1 E hl(chooseNat()) Φ := by
  iintro ⟨HT, HD, HF, Hc⟩
  lwp_choose glwp_chooseNat_count (i := 1) rfl choice_one $$ [$Hc] with %n

end Fair

/-! ## Two proofs by the laws, with the tactics

A pure step and a load in a context; an allocation, a store and a load, each in a context, at any
call specification and any hypotheses. -/

example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, !x + #1) #l) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦ v ∗
      (threadExpr i C hl(&(Exp.ofVal v) + #1) -∗ glwp β d J g g i E hl(&(Exp.ofVal v) + #1) Φ)
      ⊢ glwp β d J r g i E hl(v(λ x, !x + #1) #l) Φ := by
  iintro ⟨HT, HD, HF, Hl, H⟩
  lwp_load
  iapply H $$ HT

example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(let x := ref(#1); x ← #2; !x) ∗ thCarriers i ∅ ∗
      (threadExpr i C hl(#2) -∗ Φ hl_val(#2))
      ⊢ glwp β d J r g i E hl(let x := ref(#1); x ← #2; !x) Φ := by
  iintro ⟨HT, HD, HΦ⟩
  ihave HF : Obl.fuels ∅ 10 $$ []
  · iapply Obl.fuels_empty
  lwp_alloc l with Hl
  lwp_store
  lwp_load
  lwp_value
  imodintro
  iapply HΦ $$ HT

/-! ## Refusals -/

/-- error: lwp_load: the goal is not a glwp of HeapLang in the proof mode -/
#guard_msgs in
example (P : iProp Base GF) : P ⊢ P := by
  iintro H
  lwp_load

/-- error: lwp_store: the expression is a value -/
#guard_msgs in
example (Φ : Val → iProp Base GF) : Φ hl_val(#1) ⊢ glwp β d J r g i E hl(#1) Φ := by
  iintro H
  lwp_store

/-- error: lwp_load: no load of a location in
  hl(free(#l))
-/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(free(#l)) ∗ thCarriers i D ∗ Obl.fuels D 1
      ⊢ glwp β d J r g i E hl(free(#l)) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_load

/-- error: lwp_load: no points-to l ↦{_} _ in the context -/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ⊢ glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_load

/-- error: lwp_load: no hypothesis Wk (the layer of the witness) -/
#guard_msgs in
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ⊢
      glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, HD, HF, Hl⟩
  lwp_load $$ Wk with Hc

/--
error: lwp_load: the hypothesis Hl is not the layer Wit.layer _ _ of a witness:
  l ↦ v
-/
#guard_msgs in
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v ⊢
      glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, HD, HF, Hl⟩
  lwp_load $$ Hl with Hc

/-- error: lwp_store: the points-to Hl of l is at the fraction DFrac.own
  q: a write needs the whole points-to l ↦ _ in the spatial context -/
#guard_msgs in
example (l : Loc) (q : Qp) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#l ← #1) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦{.own q} v
      ⊢ glwp β d J r g i E hl(#l ← #1) Φ := by
  iintro ⟨HT, HD, HF, Hl⟩
  lwp_store

/--
error: lwp_xchg: the points-to Hl of l is at the fraction DFrac.discard: a write needs the
whole points-to l ↦ _ in the spatial context
-/
#guard_msgs (whitespace := lax) in
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(xchg(#l, #1)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦□ v
      ⊢ glwp β d J r g i E hl(xchg(#l, #1)) Φ := by
  iintro ⟨HT, HD, HF, #Hl⟩
  lwp_xchg

/-- error: lwp_faa: the points-to Hl of l does not hold an integer:
  hl_val(#true)
-/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(faa(#l, #1)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ hl_val(#true)
      ⊢ glwp β d J r g i E hl(faa(#l, #1)) Φ := by
  iintro ⟨HT, HD, HF, Hl⟩
  lwp_faa

/-- error: lwp_free: no hypothesis Obl.fuels D _ (the fuel of the bill of the thread) -/
#guard_msgs in
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(free(#l)) ∗ thCarriers i D ∗ l ↦ v ⊢ glwp β d J r g i E hl(free(#l)) Φ := by
  iintro ⟨HT, HD, Hl⟩
  lwp_free

-- A heap step whose redex has no unit of fuel left names the fuel.
/--
error: lwp_load: no unit of fuel left in HF : Obl.fuels D ↑0 for a step of
  hl(!#l)
-/
#guard_msgs in
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(if #true then !#l else #2) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v
      ⊢ glwp β d J r g i E hl(if #true then !#l else #2) Φ := by
  iintro ⟨HT, HD, HF, Hl⟩
  lwp_pures
  lwp_load

-- A heap step behind pure steps for which no fuel is left names the fuel.
/--
error: lwp_load: no unit of fuel left in HF : Obl.fuels D 0 for a step of
  hl((v(λ x, !x)) #l)
-/
#guard_msgs in
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(λ x, !x) #l) ∗ thCarriers i D ∗ Obl.fuels D 0 ∗ l ↦ v
      ⊢ glwp β d J r g i E hl(v(λ x, !x) #l) Φ := by
  iintro ⟨HT, HD, HF, Hl⟩
  lwp_load

-- A specification that applies nowhere where a pure step is left for want of fuel: the message of
-- the step tactics comes first.
/--
error: lwp_apply: no unit of fuel left in HF : Obl.fuels D 0 for a step of
  hl(let x := #l; (!x + #1))
-/
#guard_msgs (substring := true) in
example (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(let x := #l; !x + #1) ∗ thCarriers i D ∗ Obl.fuels D 0 ∗ l ↦ v
      ⊢ glwp β d J r g i E hl(let x := #l; !x + #1) Φ := by
  iintro ⟨HT, HD, HF, Hl⟩
  lwp_apply load_spec l v

-- `lwp_value` at an expression with a pure step left for want of fuel.
/--
error: lwp_value: no unit of fuel left in HF : Obl.fuels D 0 for a step of
  hl((#1 + #2))
lwp_value: the expression is not a value:
  hl((#1 + #2))
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1 + #2) ∗ thCarriers i D ∗ Obl.fuels D 0
      ⊢ glwp β d J r g i E hl(#1 + #2) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_value

/-- error: lwp_cmpxchg_suc: no compare-and-exchange at a location in
  hl(!#l)
-/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l) ∗ thCarriers i D ∗ Obl.fuels D 1 ⊢ glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_cmpxchg_suc

/-- error: lwp_alloc: the allocation of 2 cells has no law; only ref(v) allocates, one cell -/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(allocn(#2, #0)) ∗ thCarriers i D ∗ Obl.fuels D 1
      ⊢ glwp β d J r g i E hl(allocn(#2, #0)) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_alloc l

/-- error: lwp_fork: no hypothesis thKids i D (the children of the thread) -/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(fork(#1)) ∗ thCarriers i D ∗ Obl.fuels D 1
      ⊢ glwp β d J r g i E hl(fork(#1)) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_fork ∅

/-- error: lwp_fork: no hypothesis Obl.fuels K 1 (the fuel of the children of the forked thread) -/
#guard_msgs in
example (K : OblIds) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(fork(#1)) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ thKids i D
      ⊢ glwp β d J r g i E hl(fork(#1)) Φ := by
  iintro ⟨HT, HD, HF, HK⟩
  lwp_fork K

/-- error: lwp_value: the expression is not a value:
  hl((#1 + #2))
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1 + #2) ⊢ glwp β d J r g i E hl(#1 + #2) Φ := by
  iintro HT
  lwp_value

/-- error: lwp_finish: the goal is not a glwp of HeapLang in the proof mode -/
#guard_msgs in
example (P : iProp Base GF) : P ⊢ P := by
  iintro H
  lwp_finish

/-- error: lwp_rec: no call of a function in
  hl((#1 + #2))
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1 + #2) ∗ thCarriers i D ∗ Obl.fuels D 1
      ⊢ glwp β d J r g i E hl(#1 + #2) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_rec

/-- error: lwp_pure: the pure redex
  hl((#1 + #2))
does not match the pattern if _ then _ else _
-/
#guard_msgs in
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(#1 + #2) ∗ thCarriers i D ∗ Obl.fuels D 1
      ⊢ glwp β d J r g i E hl(#1 + #2) Φ := by
  iintro ⟨HT, HD, HF⟩
  lwp_if

-- A specification whose conclusion unifies nowhere: the error of the last attempt follows.
/-- error: lwp_apply: cannot apply the rule at a subexpression of
  hl((!#l' + #1)) -/
#guard_msgs (substring := true) in
example (l l' : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(!#l' + #1) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v
      ⊢ glwp β d J r g i E hl(!#l' + #1) Φ := by
  iintro ⟨HT, HD, HF, Hl⟩
  lwp_apply load_spec l v

end LantanaTest.HeapLang.TacticsHeap

end
