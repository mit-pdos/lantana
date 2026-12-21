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

end LantanaTest.HeapLang.Sig.Triple

end
