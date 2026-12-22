/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Standard
public import Lantana.HeapLang.Sig.Rules
public import Lantana.HeapLang.Sig.Invariants
public import Lantana.HeapLang.Sig.Claims
public import Lantana.HeapLang.Tactics
public import Lantana.ProofMode.CodeBinders
public import NoStepIndex.ProofMode.Codes

/-! # Tests of the claims of a signature

At a variable signature, closed at `heapSig`. Every step is paid by the bill of the thread, and a
heap step is its law (`glwp_load`) applied after `lwp_bind`.

* A stored function: the triples of the calls of `incr` at every context are known from its
  β-step (`Sig.known_intro_pure_step_triple`), stored in an invariant with the location that holds
  the function, loaded and called by a client through `Sig.known_lwp_triple`.
* A loop known by coinduction at one claim (`Sig.known_cofix_pure_step_triple`), paid from the
  empty bill.
* The consequence, and what is known taken as an assumption at a generated knowledge.
* Claims under binders at layers and measures (the shape of a stored task): the code, its meaning
  and its invariant. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Claims
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Iris.ProgramLogic.ToVal (ofVal)

section Variable
variable {S : Sig}

/-! ## A stored function -/

/-- The function that adds one. -/
abbrev incr : Val := hl_val(λ x, x + #1)

/-- The precondition of a call of `incr` by the thread `i` of the bill `D`: two units of the
bill's fuel, for the β-step and the addition. -/
abbrev incrPre (D : OblIds) (i : ThreadId) : S.Code := code(thCarriers i D ∗ Obl.fuels D 2)

/-- The postcondition of a call at `n`: `n + 1`, and the bill back. -/
abbrev incrPost (n : Int) (D : OblIds) (i : ThreadId) (v : Val) : S.Code :=
  code(⌜v = hl_val(#(n + 1 : Int))⌝ ∗ thCarriers i D)

/-- The calls of `incr` are known at every context, from its β-step. -/
theorem incr_known (n : Int) (D : OblIds) :
    ⊢ S.knownTriple S.known ⊤ hl(v(&incr) #n) (incrPre D) (incrPost n D) := by
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF⟩ HΦ
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF, HF'⟩
  iexists D, ∅
  isplitl [HD HF]
  · iapply stepPre_nil $$ HD HF
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  lwp_pure
  iapply glwp_value
  iapply HΦ
  iframe HT HD
  ipureintro
  rfl

/-- The specification of a function `f` that adds one: the triples of its calls at every argument
and bill, each at every context. -/
abbrev incrSpec (f : Val) : S.Code :=
  code(∀ n : Int, ∀ D : OblIds, S.knownTripleCode ⊤ hl(v(&f) #n) (incrPre D) (incrPost n D))

/-- The namespace of the function's cell. -/
abbrev fnN : Namespace := nroot.@"fn"

/-- The cell `l` holds a function that adds one. -/
abbrev fnCell (l : Loc) : S.Code := code(∃ f : Val, l ↦ f ∗ □ incrSpec f)

/-- The cell's invariant is allocated with `incr` in it. -/
theorem fnCell_alloc (l : Loc) : l ↦ incr ⊢ S.fupd ⊤ ⊤ (S.inv fnN (fnCell l)) := by
  iintro Hl
  iapply Sig.inv_alloc fnN (fnCell l)
  iexists incr
  iframe Hl
  imodintro
  iintro %n %D
  iapply incr_known n D

/-- The client: it calls the function that the cell `l` holds at `n`. -/
abbrev client (l : Loc) (n : Int) : Exp := hl((!#l) #n)

/-- The client returns `n + 1`, at every generated knowledge: it opens the invariant around the
load (the law `glwp_load`), keeps the specification of the function it loaded, and calls it by
`Sig.known_lwp_triple`. Three units of the bill's fuel: the load and the two of the call. -/
theorem client_spec (G : S.Know) [S.Generated G] (i : ThreadId) (C : List ECtxItem) (D : OblIds)
    (l : Loc) (n : Int) :
    S.inv fnN (fnCell l) ∗ threadExpr i C (client l n) ∗ thCarriers i D ∗ Obl.fuels D 3 ⊢
      S.lwpAt G i ⊤ (client l n) fun v =>
        iprop(⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗ thCarriers i D) := by
  iintro ⟨#Hinv, HT, HD, HF⟩
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 2) rfl $$ HF with ⟨HF, HF'⟩
  lwp_bind hl(!#l)
  iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
  ihave Hpre := stepPre_nil i D $$ HD HF
  iapply glwp_load l (.own 1) f $$ [HT Hpre Hl]
  · iframe HT Hpre Hl
  iintro ⟨HT, ⟨HD, -⟩, Hl⟩
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  lwp_expr_simp
  iapply Sig.known_lwp_triple (E := ⊤) (p := incrPre D) (q := incrPost n D) $$ [HT HD HF']
  · iframe HT HD HF'
    iapply Hf
  iintro %v ⟨HT, %hv, HD⟩
  iframe HT HD
  ipureintro
  exact hv

/-- From the cell holding `incr`, the client returns `n + 1` at what is known. -/
theorem client_alloc (i : ThreadId) (C : List ECtxItem) (D : OblIds) (l : Loc) (n : Int) :
    l ↦ incr ∗ threadExpr i C (client l n) ∗ thCarriers i D ∗ Obl.fuels D 3 ⊢
      S.lwp i ⊤ (client l n) fun v =>
        iprop(⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗ thCarriers i D) := by
  iintro ⟨Hl, H⟩
  iapply Sig.fupd_glwp
  imod fnCell_alloc l $$ Hl with #Hinv
  imodintro
  iapply client_spec S.known i C D l n $$ [Hinv H]
  iframe Hinv H

/-! ## A loop, by coinduction at one claim -/

/-- The function that calls itself for ever. -/
abbrev loop : Val := hl_val(rec f x := f x)

/-- A call of `loop` by a thread of the empty bill, whose fuel is free. -/
abbrev loopPre (i : ThreadId) : S.Code := code(thCarriers i ∅)

/-- No call of `loop` returns. -/
abbrev loopPost (_ : ThreadId) (_ : Val) : S.Code := code(False)

/-- The calls of `loop` are known by coinduction at the one claim: after the β-step, paid from the
empty bill, the reduct is the call itself, run by the hypothesis of the coinduction. -/
theorem loop_known : ⊢ S.knownTriple S.known ⊤ hl(v(&loop) #()) loopPre loopPost := by
  refine Sig.known_cofix_pure_step_triple fun G _ hself C i {r g} => ?_
  iintro %Φ ⟨-, HD⟩ HΦ
  iexists ∅, ∅
  isplitl [HD]
  · iapply stepPre_nil $$ HD
    iapply Obl.fuels_empty
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  iapply Sig.known_lwp_triple (E := ⊤) (p := loopPre) (q := loopPost) $$ [HT HD]
  · iframe HT HD
    iapply hself
  iexact HΦ

/-! ## Consequence and what is known -/

/-- The calls of `incr`, with the value forgotten. -/
example (n : Int) (D : OblIds) :
    S.knownTriple S.known ⊤ hl(v(&incr) #n) (incrPre D) (incrPost n D) ⊢
      S.knownTriple S.known ⊤ hl(v(&incr) #n) (incrPre D) fun i _ => code(thCarriers i D) := by
  refine emp_sep.2.trans (wand_elim (Sig.known_consequence_triple fun G _ i => ?_))
  iintro ⟨-, HP⟩
  imodintro
  iframe HP
  iintro %v ⟨-, HD⟩
  imodintro
  iexact HD

/-- What is known holds at every generated knowledge, as an assumption. -/
example (G : S.Know) [S.Generated G] (n : Int) (D : OblIds) :
    S.knownTriple S.known ⊤ hl(v(&incr) #n) (incrPre D) (incrPost n D) ⊢
      S.knownTriple G ⊤ hl(v(&incr) #n) (incrPre D) (incrPost n D) := by
  iintro H
  iexact H

/-! ## Claims under binders at layers and measures

The shape of a stored task (`Lantana.HeapLang.Task`): the calls of `f a`, paid by `μ` units of
fuel at a layer `ℓt` below `ℓ` for each obligation of every bill. -/

/-- The precondition has a code: it reads the same at every knowledge. -/
example (ℓt : Layer) (μ : Measure) (K D : OblIds) (p : Parent) (K' : OblIds) (i : ThreadId) :
    HasCode S.level iprop(thKids i D ∗ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓt μ) ∗
      Par.kids p K' ∗ ⌜K ⊆ K'⌝) :=
  inferInstance

/-- The precondition of a call by the thread `i` of the bill `D`. -/
abbrev callPre (ℓt : Layer) (μ : Measure) (D : OblIds) (i : ThreadId) : S.Code :=
  code(thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓt μ))

/-- The calls of `f a` below the layer `ℓ`, at every bill, as a code. -/
abbrev callsBelow (ℓ : Layer) (f a : Val) : S.Code :=
  code(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure, ∀ D : OblIds,
    S.knownTripleCode ⊤ hl(v(&f) v(&a)) (callPre ℓt μ D) fun i _ => code(thCarriers i D))

/-- The code means the claims at every context, at every knowledge. -/
example (ℓ : Layer) (f a : Val) :
    (callsBelow ℓ f a : S.Code).Means fun G => iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure,
      ∀ (D : OblIds) (C : List ECtxItem),
        G (S.tripleClaim C ⊤ hl(v(&f) v(&a)) (callPre ℓt μ D) fun i _ => code(thCarriers i D))) :=
  inferInstance

/-- An invariant stores the code from the claims, known at every context. -/
example (N : Namespace) (ℓ ℓt : Layer) (hℓ : ℓt < ℓ) (μ : Measure) (f a : Val) :
    (∀ D : OblIds,
        S.knownTriple S.known ⊤ hl(v(&f) v(&a)) (callPre ℓt μ D) fun i _ => code(thCarriers i D)) ⊢
      S.fupd ⊤ ⊤ (S.inv N (callsBelow ℓ f a)) := by
  iintro H
  iapply Sig.inv_alloc N (callsBelow ℓ f a)
  iexists ℓt
  isplitr
  · ipureintro
    exact hℓ
  iexists μ
  iexact H

end Variable

/-! ## Closed -/

example (i : ThreadId) (C : List ECtxItem) (D : OblIds) (l : Loc) (n : Int) :
    l ↦ incr ∗ threadExpr i C (client l n) ∗ thCarriers i D ∗ Obl.fuels D 3 ⊢
      heapSig.lwp i ⊤ (client l n) fun v =>
        iprop(⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗ thCarriers i D) :=
  client_alloc i C D l n

example : ⊢ heapSig.knownTriple heapSig.known ⊤ hl(v(&loop) #()) loopPre loopPost := loop_known

end LantanaTest.HeapLang.Sig.Claims

end
