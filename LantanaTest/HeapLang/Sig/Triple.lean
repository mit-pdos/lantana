/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Triple
public import Lantana.HeapLang.TemporalLaws
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.ProofMode.Codes

/-! # Tests of the triple of a signature

At a variable signature.

* `lwp_start`: what it names (the knowledge, under the name given if one is, the context, the
  postcondition, the token `HT`), what it clears (the hypotheses of coinduction, when unused),
  that the user's binders keep their names, that a triple whose precondition holds a judgment or
  a triple opens, and the goals it refuses, each pinned by its message.
* `lwp_apply`: a triple lemma at a subexpression, the token framed in the goal of the
  precondition, a binder in the postcondition, no pattern; a triple hypothesis at a named
  knowledge; a known triple under quantifiers at a named knowledge, and what is known at a
  generated knowledge.
* A loop by `lwp_cofix` after `lwp_start`.
* The stored functions of `LantanaTest/HeapLang/Sig/Claims.lean` in the notation: `incr`, its
  cell and its client as triples; the callback that stores itself, its known calls and the
  program as a triple. The heap steps are the heap tactics, the calls `lwp_apply` of the known
  triple.
* The flag of `LantanaTest/HeapLang/Sig/Temporal.lean` in the notation, the setter's
  specification a triple. -/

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

/-- `lwp_smart_apply` of a known triple: the pure steps first, paid from the fuel given. -/
example (G : S.Know) (i : ThreadId) (f : Val) (n : Int) (D : OblIds) (Φ : Val → S.iProp) :
    (∀ (m : Int) (D' : OblIds), known[G](l{{ thCarriers j D' ∗ Obl.fuels D' 2 }} hl(v(&f) #m) @
      j ; ⊤ l{{ v, ⌜v = hl_val(#(m + 1 : Int))⌝ ∗ thCarriers j D' }})) ∗
      threadExpr i [] hl(let x := #n; v(&f) x) ∗ thCarriers i D ∗ Obl.fuels D 4 ∗
      (∀ v, threadExpr i [] (ofVal v) ∗ (⌜v = hl_val(#(n + 1 : Int))⌝ ∗ thCarriers i D) -∗ Φ v) ⊢
      LWP hl(let x := #n; v(&f) x) @ G ; i ; ⊤ {{ Φ }} := by
  iintro ⟨Hf, HT, HD, HF, HΦ⟩
  lwp_smart_apply Hf $$ %n %D [$HD $HF]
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

/-! ## A loop, by coinduction after `lwp_start` -/

section Cofix
variable {S : Sig}

/-- A counter that counts for ever. -/
abbrev counter : Val := hl_val(rec loop x := loop (x + #1))

/-- The counter from any integer, its bill empty: no call returns. -/
theorem counter_spec (i : ThreadId) (n : Int) :
    l{{ thCarriers i ∅ }} hl(v(&counter) #n) @ i l{{ v, RET v; False }} := by
  lwp_start
  iintro HD -
  lwp_cofix as IH generalizing %n
  ihave HF : Obl.fuels ∅ 2 $$ []
  · iapply Obl.fuels_empty
  lwp_pures
  iapply IH $$ %(n + 1) HT HD

end Cofix

/-! ## Stored functions, restated -/

section Claims
variable {S : Sig}

/-- The function that adds one. -/
abbrev incr : Val := hl_val(λ x, x + #1)

/-- The calls of `incr` are known at every context, from its β-step. -/
theorem incr_known (n : Int) (D : OblIds) :
    ⊢@{S.iProp} known(l{{ thCarriers i D ∗ Obl.fuels D 2 }} hl(v(&incr) #n) @ i ; ⊤
      l{{ v, ⌜v = hl_val(#(n + 1 : Int))⌝ ∗ thCarriers i D }}) := by
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF⟩ HΦ
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF, HF'⟩
  iexists D, ∅
  isplitl [HD HF]
  · iapply stepPre_nil $$ HD HF
  iintro ⟨HT, HD, -⟩
  lwp_pures
  lwp_value
  iapply HΦ
  iframe HT HD
  ipureintro
  rfl

/-- The specification of a function `f` that adds one: its calls at every argument and bill. -/
abbrev incrSpec (f : Val) : S.Code :=
  code(∀ n : Int, ∀ D : OblIds, known(l{{ thCarriers i D ∗ Obl.fuels D 2 }} hl(v(&f) #n) @ i ; ⊤
    l{{ v, ⌜v = hl_val(#(n + 1 : Int))⌝ ∗ thCarriers i D }}))

/-- The namespace of the function's cell. -/
abbrev fnN : Namespace := nroot.@"fn"

/-- The cell `l` holds a function that adds one. -/
abbrev fnCell (l : Loc) : S.Code := code(∃ f : Val, l ↦ f ∗ □ incrSpec f)

/-- The cell's invariant is allocated with `incr` in it. -/
theorem fnCell_alloc (l : Loc) : l ↦ incr ⊢ |={⊤}=> inv fnN (fnCell l) := by
  iintro Hl
  iapply Sig.inv_alloc fnN (fnCell l)
  iexists incr
  iframe Hl
  imodintro
  iintro %n %D
  iapply incr_known n D

/-- The client: it calls the function that the cell `l` holds at `n`. -/
abbrev client (l : Loc) (n : Int) : Exp := hl((!#l) #n)

/-- The client returns `n + 1`: it opens the invariant around the load, keeps the specification
of the function it loaded, and calls it. -/
theorem client_spec (G : S.Know) [S.Generated G] (i : ThreadId) (D : OblIds) (l : Loc) (n : Int) :
    l{{ inv fnN (fnCell l) ∗ thCarriers i D ∗ Obl.fuels D 3 }} (client l n) @ G ; i ; ⊤
    l{{ v, RET v; ⌜v = hl_val(#(n + 1 : Int))⌝ ∗ thCarriers i D }} := by
  lwp_start
  iintro ⟨#Hinv, HD, HF⟩ HΦ
  lwp_bind hl(!#l)
  iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
  lwp_load
  lwp_value
  imodintro
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  lwp_apply Hf $$ %n %D [$HD $HF] with %v ⟨HT, HQ⟩
  iapply HΦ
  iframe HT HQ

/-- From the cell holding `incr`, the client returns `n + 1` at what is known. -/
theorem client_alloc (i : ThreadId) (D : OblIds) (l : Loc) (n : Int) :
    l{{ l ↦ incr ∗ thCarriers i D ∗ Obl.fuels D 3 }} (client l n) @ S.known ; i ; ⊤
    l{{ v, RET v; ⌜v = hl_val(#(n + 1 : Int))⌝ ∗ thCarriers i D }} := by
  lwp_start
  iintro ⟨Hl, HD, HF⟩ HΦ
  iapply Sig.fupd_glwp
  imod fnCell_alloc l $$ Hl with #Hinv
  imodintro
  lwp_apply client_spec $$ [$Hinv $HD $HF]
  iexact HΦ

/-! ## The callback that stores itself, restated -/

/-- The task of the cell `l`: at `n > 0` it puts itself in the cell and calls what the cell held
at `n - 1`. Reducible, so that instance search finds its β-step. -/
abbrev task (l : Loc) : Val :=
  hl_val(rec f n := if n ≤ #0 then #() else (xchg(#l, f)) (n - #1))

/-- The fuel of a call at `n`: five steps for each level of the recursion, three for the last. -/
def cost (n : Int) : Nat := 5 * n.toNat + 3

/-- The calls of `t` at every argument and bill, each at every context. -/
abbrev callsOf (t : Val) : S.Code :=
  code(∀ n : Int, ∀ D : OblIds, known(l{{ thCarriers i D ∗ Obl.fuels D (cost n : Measure) }}
    hl(v(&t) #n) @ i ; ⊤ l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers i D }}))

/-- The namespace of the task's cell. -/
abbrev taskN : Namespace := nroot.@"task"

/-- The cell `l` holds a task each call of which is known. -/
abbrev taskCell (l : Loc) : S.Code := code(∃ t : Val, l ↦ t ∗ □ callsOf t)

/-- The calls of the task of the cell `l` are known from the cell's invariant, by coinduction over
every argument and bill at once: after the β-step the task at `n ≤ 0` returns, and at `n > 0` it
puts itself back in the cell, closes it with its own calls by the hypothesis of the coinduction,
and calls what it took at `n - 1`. -/
theorem task_known (l : Loc) (n : Int) (D : OblIds) :
    inv taskN (taskCell l) ⊢ known(l{{ thCarriers i D ∗ Obl.fuels D (cost n : Measure) }}
      hl(v(&(task l)) #n) @ i ; ⊤ l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers i D }}) := by
  refine Sig.known_cofix_map_pure_step_triple (R := fun _ => S.inv taskN (taskCell l))
    (E := fun _ => ⊤) (e := fun j : Int × OblIds => hl(v(&(task l)) #(j.1)))
    (p := fun j i => code(thCarriers i j.2 ∗ Obl.fuels j.2 (cost j.1 : Measure)))
    (q := fun j i v => code(⌜v = hl_val(#())⌝ ∗ thCarriers i j.2))
    (fun G _ hself j C i {r g} => ?_) (fun _ => purePrimStep_of_pureExecCtx trivial) (n, D)
  obtain ⟨n, D⟩ := j
  dsimp only
  iintro %Φ ⟨#Hinv, HD, HF⟩ HΦ
  by_cases hn : n ≤ 0
  · icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 2) (by unfold cost; omega) $$ HF with ⟨HF1, HF⟩
    iexists D, ∅
    isplitl [HD HF1]
    · iapply stepPre_nil $$ HD HF1
    iintro ⟨HT, HD, -⟩
    lwp_pure
    rw [decide_eq_true hn]
    lwp_pure
    lwp_value
    imodintro
    iapply HΦ
    iframe HT HD
    ipureintro
    rfl
  icases Obl.fuels_add_nat D (m₁ := 5) (m₂ := cost (n - 1)) (by unfold cost; omega) $$ HF
    with ⟨HF, HFc⟩
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 4) rfl $$ HF with ⟨HF1, HF⟩
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  lwp_pure
  rw [decide_eq_false hn]
  lwp_pures
  lwp_bind hl(xchg(#l, v(&(task l))))
  iinv Hinv with ⟨%t, Hl, #Ht⟩ Hclose
  lwp_xchg
  lwp_value
  imodintro
  imod Hclose $$ [Hl]
  · iexists task l
    iframe Hl
    imodintro
    iintro %n' %D'
    iapply hself (n', D') $$ Hinv
  imodintro
  lwp_apply Ht $$ %(n - 1) %D [$HD $HFc]
  iexact HΦ

/-- The program: it allocates a cell, puts the task of the cell in it and calls what the cell holds
at `k`. -/
def main (k : Int) : Exp :=
  hl(let c := ref(#()); c ← (rec f n := if n ≤ #0 then #() else (xchg(c, f)) (n - #1));
    (!c) #k)

/-- The fuel of the program at `k`: the call, and the program's own eight steps. -/
def mainCost (k : Int) : Nat := cost k + 8

/-- The program returns `()` at what is known: the cell's invariant is allocated once the cell
holds the task, closed by the task's calls (`task_known`). -/
theorem main_spec (k : Int) (i : ThreadId) (D : OblIds) :
    l{{ thCarriers i D ∗ Obl.fuels D (mainCost k : Measure) }} (main k) @ S.known ; i ; ⊤
    l{{ v, RET v; ⌜v = hl_val(#())⌝ ∗ thCarriers i D }} := by
  lwp_start
  iintro ⟨HD, HF⟩ HΦ
  icases Obl.fuels_add_nat D (m₁ := 8) (m₂ := cost k) (by unfold mainCost; omega) $$ HF
    with ⟨HF, HFc⟩
  unfold main
  lwp_alloc l with Hl
  lwp_pures
  lwp_store
  iapply Sig.fupd_glwp
  imod Sig.inv_alloc_self taskN (taskCell l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists task l
    iframe Hl
    imodintro
    iintro %n %D'
    iapply task_known l n D' $$ Hinv
  imodintro
  lwp_pures
  lwp_bind hl(!#l)
  iinv Hinv with ⟨%t, Hl, #Ht⟩ Hclose
  lwp_load
  lwp_value
  imodintro
  imod Hclose $$ [Hl]
  · iexists t
    iframe Hl Ht
  imodintro
  lwp_apply Ht $$ %k %D [$HD $HFc] with %v ⟨HT, HQ⟩
  iapply HΦ
  iframe HT HQ

end Claims


/-! ## The flag, restated

The flag of `LantanaTest/HeapLang/Sig/Temporal.lean`, written as a library would write it: its
invariant and its predicate in the notation, and the setter's specification as a triple. -/

section Flag
variable {S : Sig}
open Ordinals (Ordinal)

/-- `λ x, x ← 1`. -/
def set : Val := hl_val(λ x, x ← #1)

/-- The root namespace of the flag. -/
abbrev flagN : Namespace := nroot.@"flag"

/-- The namespace of the flag's always. -/
abbrev alwaysN : Namespace := flagN.@"always"

/-- The namespace of the flag's until. -/
abbrev pointsToN : Namespace := flagN.@"pointsto"

/-- The content of the flag's always: half of the until on `k`, `0` until `1`, or `k` discharged
and the flag `1`. -/
abbrev flagInv (l : Loc) (k : OblId) : S.Code :=
  code(untilI 0 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (l ↦ hl_val(#1)) ∨
    (Obl.discharged k ∗ l ↦ hl_val(#1)))

/-- The flag `l` on the obligation `k` of the witness layer `ℓ`. -/
def isFlag (l : Loc) (k : OblId) (ℓ : Layer) : S.iProp :=
  iprop(Wit.layer k ℓ ∗ alwaysI 1 alwaysN (flagInv l k))

/-- The setter's token: the other half of the until. -/
def flagTk (l : Loc) (k : OblId) : S.iProp :=
  untilI 0 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (l ↦ hl_val(#1))

instance isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) :
    Persistent (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

/-- A flag is allocated with its token from a location that holds `0`, on a fresh obligation of
the parent `p`. -/
theorem isFlag_init (G : S.Know) (E : NSet Name) (l : Loc) (p : Parent) (K B : OblIds)
    (ℓ : Layer) (μ : Measure) :
    Par.le p ℓ ⊢ l ↦ hl_val(#0) -∗ Par.kids p K -∗ Par.bill p B -∗
      |={E}=>m[G] ∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗ Par.bill p (B.insert k) ∗
        oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ flagTk l k ∗ isFlag l k ℓ := by
  iintro #Hle Hl Kp HB
  imod Level.untilI_alloc (E := E) p K B ℓ μ $$ Hle Kp HB with ⟨%k, %hk, Kp, HB, Kk, Fk, #Wk, H⟩
  imod H $$ %E %0 %pointsToN %code(l ↦ hl_val(#0)) %code(l ↦ hl_val(#1)) Hl with H
  icases Level.untilI_frac_split (q₁ := Qp.half 1) (q₂ := Qp.half 1) (Qp.half_add_half 1).symm
    $$ H with ⟨H1, H2⟩
  imod Level.alwaysI_alloc (E := E) (s := 1) (N := alwaysN) (p := flagInv l k) $$ [H1] with #HA
  · ileft
    iexact H1
  imodintro
  iexists k
  unfold flagTk isFlag
  iframe Kp HB Kk Fk H2 Wk HA
  ipureintro
  exact hk

/-- The setter discharges the flag's obligation: from the token and a child `k` of `p` with no
children of its own, the flag `1` is stored and `k` discharged, paid by the bill `B` of the thread
with the fuel `μ` of each of its obligations. -/
theorem set_spec : ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (B : OblIds) (p : Parent)
    (K : OblIds) (k : OblId) (ℓ : Layer),
    l{{ thCarriers i B ∗ ([∗set] g ∈ B, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i B ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  refine ⟨2, fun i l B p K k ℓ => ?_⟩
  lwp_start
  iintro ⟨HB, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  ihave HF := Obl.fuels_init B 2 0 $$ HF
  unfold isFlag set flagTk
  icases Hflag with ⟨#Wk, #HA⟩
  lwp_pures
  iinv HA with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply Level.untilI_discharged_false $$ HU Hd
  ihave HU := Level.untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  imod Level.untilI_discharge (G := G) (E := ⊤ \ ↑alwaysN) $$ HU with ⟨Hl, Hdis⟩
  lwp_store
  lwp_value
  imod Hdis $$ %p %K %hk HK Hkk Hl %_ with H
  imodintro
  imod H with ⟨Hl, HK, #Hd⟩
  imodintro
  isplitl [Hl]
  · iright
    iframe Hl
    iexact Hd
  iapply HΦ
  iframe HT HB HK Hd

/-- `rec wait x := if !x ≠ 1 then wait x else 1`. -/
def wait : Val := hl_val(rec wait x := if ~(!x = #1) then wait x else #1)

/-- The waiter's specification, a statement: from the flag `l` and the bill `B` of the thread with
the fuel `μ` of each of its obligations at the layer above the flag's, it returns `1` with `k`
discharged. -/
example : Prop := ∃ μ : Measure, ∀ (i : ThreadId) (l : Loc) (B : OblIds) (k : OblId) (ℓ : Layer),
  l{{ thCarriers i B ∗ ([∗set] g ∈ B, Obl.fuel g ℓ.succ μ) ∗ isFlag l k ℓ }}
    hl(v(&wait) #l) @ i
  l{{ RET hl_val(#1); thCarriers i B ∗ Obl.discharged k }}

end Flag

end LantanaTest.HeapLang.Sig.Triple

end
