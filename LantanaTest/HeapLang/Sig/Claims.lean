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

At a variable signature. A stored function: the triples of the calls of `incr` at every context
are known from its β-step (`Sig.known_intro_pure_step_triple`), stored in an invariant with the
location that holds the function, loaded and called by a client through `Sig.known_lwp_triple`.
-/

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

end Variable

end LantanaTest.HeapLang.Sig.Claims

end
