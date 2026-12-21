/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Triple

/-! # Tests of the triple of a signature

`lwp_start` at a variable signature: what it names (the knowledge, under the name given if one
is, the context, the postcondition, the token `HT`), what it clears (the hypotheses of
coinduction, when unused), that the user's binders keep their names, that a triple whose
precondition holds a judgment or a triple opens, and the goals it refuses, each pinned by its
message. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Triple
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open scoped Lantana.Sig
open Iris.ProgramLogic.ToVal (ofVal)

/-! ## `lwp_start` -/

section Start
variable {S : Sig}

/-- A read: the knowledge `G`, the context `C`, the postcondition `Φ` and the token `HT`. -/
example (i : ThreadId) (D : OblIds) (l : Loc) :
    l{{ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ hl_val(#1) }} hl(!#l) @ i
    l{{ v, RET v; ⌜v = hl_val(#1)⌝ ∗ thCarriers i D ∗ l ↦ hl_val(#1) }} := by
  lwp_start
  guard_hyp G : S.Know
  guard_hyp C : List ECtxItem
  guard_hyp Φ : Val → S.iProp
  iintro ⟨HD, HF, Hl⟩ HΦ
  lwp_load
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD Hl
  ipureintro
  rfl

/-- The knowledge under the name given. -/
example (i : ThreadId) (P : S.iProp) : l{{ P }} hl(#1) @ i l{{ v, RET v; P }} := by
  lwp_start as G'
  guard_hyp G' : S.Know
  iintro HP HΦ
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HP

/-- A triple whose precondition holds a triple and a judgment opens: the shape of the statement
classifies it, not an occurrence of a judgment. -/
example (G : S.Know) (i : ThreadId) (e : Exp) (P Q : S.iProp) (Ψ : Val → S.iProp) :
    l{{ (l{{ P }} e @ G ; i ; ⊤ l{{ v, RET v; Q }}) ∗ P ∗ LWP e @ G ; i ; ⊤ {{ Ψ }} }}
      e @ G ; i ; ⊤ l{{ v, RET v; Q }} := by
  lwp_start
  iintro ⟨#Hspec, HP, -⟩ HΦ
  iapply Hspec $$ [HT HP]
  · iframe HT HP
  iexact HΦ

/-- The binders of the user keep their names, those of the triple are named apart; the
hypotheses of coinduction go. -/
example (G : S.Know) (C : Nat) (i : ThreadId) (_ : G = G) : ∀ r : Nat,
    l{{ ⌜r = C⌝ }} hl(#1) @ i l{{ v, RET v; ⌜r = C⌝ }} := by
  lwp_start
  guard_hyp G : S.Know
  guard_hyp C : Nat
  guard_hyp r : Nat
  guard_hyp G_1 : S.Know
  guard_hyp C_1 : List ECtxItem
  fail_if_success guard_hyp g
  iintro %h HΦ
  lwp_value
  imodintro
  iapply HΦ
  iframe HT
  ipureintro
  exact h

/-- A statement written out: its names stay, and the hypotheses of coinduction stay where they
are used. -/
example (i : ThreadId) (E : NSet Name) :
    ∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
      ⊢ ∀ Φ, threadExpr i C hl(#1) ∗ ⌜r = g⌝ -∗ (∀ v, threadExpr i C (ofVal v) -∗ Φ v) -∗
        S.glwpAt G r g i E hl(#1) Φ := by
  lwp_start
  guard_hyp G : S.Know
  guard_hyp r
  guard_hyp g
  guard_hyp C : List ECtxItem
  iintro %_ HΦ
  lwp_value
  iapply HΦ $$ HT

-- A disjunction of two triples is not a triple.
/--
error: lwp_start: the goal is not the statement of a triple,
`l{{ P }} e @ i ; E l{{ x, RET w; Q }}`:
  (∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
      ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ v, threadExpr i C hl(v(&v)) ∗ P -∗ Φ v) -∗ S.glwpAt G r g i
      ⊤ e Φ) ∨
    ∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
      ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ v, threadExpr i C hl(v(&v)) ∗ P -∗ Φ v) -∗ S.glwpAt G r g i
      ⊤ e Φ
-/
#guard_msgs (whitespace := lax) in
example (i : ThreadId) (e : Exp) (P : S.iProp) :
    (l{{ P }} e @ i l{{ v, RET v; P }}) ∨ (l{{ P }} e @ i l{{ v, RET v; P }}) := by
  lwp_start

-- A judgment is not a triple.
/--
error: lwp_start: the goal is not the statement of a triple,
`l{{ P }} e @ i ; E l{{ x, RET w; Q }}`:
  ⊢ S.lwp i ⊤ e fun _v => P
-/
#guard_msgs (whitespace := lax) in
example (i : ThreadId) (e : Exp) (P : S.iProp) : ⊢ LWP e @ i {{ _v, P }} := by
  lwp_start

-- A triple in a proposition is not the statement of one.
/--
error: lwp_start: the goal is not the statement of a triple,
`l{{ P }} e @ i ; E l{{ x, RET w; Q }}`:
  ⊢ □ ∀ C Φ, threadExpr i C e ∗ P -∗ (∀ v, threadExpr i C hl(v(&v)) ∗ P -∗ Φ v) -∗ S.lwpAt G i ⊤ e Φ
-/
#guard_msgs (whitespace := lax) in
example (G : S.Know) (i : ThreadId) (e : Exp) (P : S.iProp) :
    ⊢ iprop(l{{ P }} e @ G ; i ; ⊤ l{{ v, RET v; P }}) := by
  lwp_start

-- A statement that holds a judgment at the postcondition, but whose conclusion is not it.
/--
error: lwp_start: the goal is not the statement of a triple,
`l{{ P }} e @ i ; E l{{ x, RET w; Q }}`:
  ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ v, Φ v) -∗ S.lwp i ⊤ e Φ ∗ P
-/
#guard_msgs (whitespace := lax) in
example (i : ThreadId) (C : List ECtxItem) (e : Exp) (P : S.iProp) :
    ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ v, Φ v) -∗ LWP e @ i {{ Φ }} ∗ P := by
  lwp_start

-- The name of a knowledge that the triple does not bind.
/--
error: lwp_start: the knowledge of this triple is not bound by it:
  G
-/
#guard_msgs (whitespace := lax) in
example (G : S.Know) (i : ThreadId) (e : Exp) (P : S.iProp) :
    l{{ P }} e @ G ; i ; ⊤ l{{ v, RET v; P }} := by
  lwp_start as G'

-- The name of a knowledge where the triple is at what is known.
/--
error: lwp_start: this triple is at what is known, `S.known`
-/
#guard_msgs (whitespace := lax) in
example (i : ThreadId) (C : List ECtxItem) (e : Exp) (P : S.iProp) :
    ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ v, Φ v) -∗ LWP e @ i {{ Φ }} := by
  lwp_start as G'

end Start

/-! ## `lwp_apply` -/

section Apply
variable {S : Sig}

/-- A read, as a triple. -/
theorem load_triple (i : ThreadId) (D : OblIds) (l : Loc) (v : Val) :
    l{{ thCarriers i D ∗ Obl.fuels D 1 ∗ l ↦ v }} hl(!#l) @ i
    l{{ RET v; thCarriers i D ∗ l ↦ v }} := by
  lwp_start
  iintro ⟨HD, HF, Hl⟩ HΦ
  lwp_load
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD Hl

/-- An allocation, as a triple with a binder in its postcondition. -/
theorem alloc_triple (i : ThreadId) (D : OblIds) (v : Val) :
    l{{ thCarriers i D ∗ Obl.fuels D 1 }} hl(ref(v(&v))) @ i
    l{{ (l : Loc), RET hl_val(#l); thCarriers i D ∗ l ↦ v }} := by
  lwp_start
  iintro ⟨HD, HF⟩ HΦ
  lwp_alloc l with Hl
  lwp_value
  imodintro
  iapply HΦ $$ %l
  iframe HT HD Hl

/-- A client: the triple applied at a subexpression, bound first; the token is framed in the goal
of the precondition, which the hypotheses framed close. -/
example (i : ThreadId) (D : OblIds) (l : Loc) :
    l{{ thCarriers i D ∗ Obl.fuels D 2 ∗ l ↦ hl_val(#1) }} hl(!#l + #1) @ i
    l{{ RET hl_val(#2); thCarriers i D ∗ l ↦ hl_val(#1) }} := by
  lwp_start
  iintro ⟨HD, HF, Hl⟩ HΦ
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF, HF'⟩
  lwp_apply load_triple $$ [$HD $HF $Hl] with ⟨HT, HD, Hl⟩
  lwp_binop
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD Hl

/-- The goal of the precondition is left without the token, with the hypotheses given. -/
example (i : ThreadId) (D : OblIds) (v : Val) (Φ : Val → S.iProp) :
    threadExpr i [] hl(!ref(v(&v))) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (∀ w, threadExpr i [] (ofVal w) ∗ thCarriers i D -∗ Φ w) ⊢
      LWP hl(!ref(v(&v))) @ i {{ Φ }} := by
  iintro ⟨HT, HD, HF, HΦ⟩
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF, HF'⟩
  lwp_apply alloc_triple i D v $$ [HD HF]
  · iframe HD HF
  iintro %l ⟨HT, HD, Hl⟩
  lwp_apply load_triple $$ [HD HF' Hl]
  · iframe HD HF' Hl
  iintro ⟨HT, HD, -⟩
  iapply HΦ
  iframe HT HD

/-- A value, as a triple with the empty precondition. -/
theorem value_triple (i : ThreadId) : l{{ emp }} hl(#1) @ i l{{ RET hl_val(#1); emp }} := by
  lwp_start
  iintro - HΦ
  lwp_value
  imodintro
  iapply HΦ
  iframe HT

/-- With no pattern, the token is framed in a goal of its own; the precondition `emp` left is
closed. -/
example (i : ThreadId) (Φ : Val → S.iProp) :
    threadExpr i [] hl(#1) ∗ (threadExpr i [] hl(#1) -∗ Φ hl_val(#1)) ⊢
      LWP hl(#1) @ i {{ Φ }} := by
  iintro ⟨HT, HΦ⟩
  lwp_apply value_triple
  iintro ⟨HT, -⟩
  iapply HΦ $$ HT

/-- A triple in a proposition, a hypothesis, at a named knowledge. -/
example (G : S.Know) (i : ThreadId) (e : Exp) (P Q : S.iProp) (Φ : Val → S.iProp) :
    (l{{ P }} e @ G ; i ; ⊤ l{{ v, RET v; Q }}) ∗ threadExpr i [] e ∗ P ∗
      (∀ v, threadExpr i [] (ofVal v) ∗ Q -∗ Φ v) ⊢ LWP e @ G ; i ; ⊤ {{ Φ }} := by
  iintro ⟨#Hspec, HT, HP, HΦ⟩
  lwp_apply Hspec $$ [$HP]
  iexact HΦ

/-- A known triple, a hypothesis at a named knowledge under two quantifiers: given the
quantifiers, the triple applies at a subexpression and leaves the continuation, the token back at
the whole expression. -/
example (G : S.Know) (i : ThreadId) (f : Val) (n : Int) (D : OblIds) (Φ : Val → S.iProp) :
    (∀ (m : Int) (D' : OblIds), known[G](l{{ thCarriers j D' ∗ Obl.fuels D' 2 }} hl(v(&f) #m) @
      j ; ⊤ l{{ v, ⌜v = hl_val(#(m + 1 : Int))⌝ ∗ thCarriers j D' }})) ∗
      threadExpr i [] hl(v(&f) #n + #1) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (∀ v, threadExpr i [] hl(v(&v) + #1) ∗ (⌜v = hl_val(#(n + 1 : Int))⌝ ∗ thCarriers i D) -∗
        LWP hl(v(&v) + #1) @ G ; i ; ⊤ {{ Φ }}) ⊢
      LWP hl(v(&f) #n + #1) @ G ; i ; ⊤ {{ Φ }} := by
  iintro ⟨Hf, HT, HD, HF, HΦ⟩
  lwp_apply Hf $$ %n %D [$HD $HF]
  iexact HΦ

/-- What is known, at a generated knowledge: the known triple is taken at the goal's; the side
condition that the tactic of the rule does not prove is left as a goal. -/
example (G : S.Know) [S.Generated G] (i : ThreadId) (e : Exp) (p : S.Code) (q : Val → S.Code)
    (P : S.Know → S.iProp) (Q : Val → S.Know → S.iProp) [p.Means P] [∀ v, (q v).Means (Q v)]
    (Φ : Val → S.iProp) (hv : Iris.ProgramLogic.ToVal.toVal e = none) :
    known(l{{ p }} e @ j ; ⊤ l{{ v, q v }}) ∗ threadExpr i [] e ∗ P G ∗
      (∀ v, threadExpr i [] (ofVal v) ∗ Q v G -∗ Φ v) ⊢ LWP e @ G ; i ; ⊤ {{ Φ }} := by
  iintro ⟨Hf, HT, HP, HΦ⟩
  lwp_apply Hf $$ [$HP]
  · iexact HΦ
  exact hv

end Apply

end LantanaTest.HeapLang.Sig.Triple

end
