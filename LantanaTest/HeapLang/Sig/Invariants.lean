/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Standard
public import Lantana.HeapLang.Sig.Rules
public import Lantana.HeapLang.Sig.Invariants
public import Lantana.HeapLang.Tactics
public import Lantana.ProofMode.CodeBinders
public import NoStepIndex.ProofMode.Codes

/-! # Tests of the invariants, saved propositions and stored updates of a signature

At a variable signature: a cell `l` that holds a natural number, in an invariant, allocated (also
open, then closed) and opened by `iinv` around a load (the heap step is the law `glwp_load`, applied
after `lwp_bind`, then the pure steps by `lwp_pure`); saved propositions allocated, written and
agreeing; a stored update that allocates the invariant of the cell, known and run. At `heapSig`, the
same closed. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Invariants
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Iris.ProgramLogic.ToVal (ofVal)

section Variable
variable {S : Sig}

/-! ## The invariant of a cell -/

/-- The namespace of the cell's invariant. -/
abbrev cellN : Namespace := nroot.@"cell"

/-- The cell `l` holds a natural number. -/
abbrev cell (l : Loc) : S.Code := code(∃ n : Nat, l ↦ hl_val(#(n : Int)))

example (l : Loc) : (cell l : S.Code).Means fun _ => iprop(∃ n : Nat, l ↦ hl_val(#(n : Int))) :=
  inferInstance

/-- The invariant is allocated from the cell holding `0`, at every knowledge. -/
theorem cell_alloc (G : S.Know) (E : NSet Name) (l : Loc) :
    l ↦ hl_val(#0) ⊢ S.fupdAt G E E (S.inv cellN (cell l)) := by
  iintro Hl
  iapply Sig.inv_alloc cellN (cell l)
  iexists 0
  iexact Hl

/-- The invariant allocated open, then closed by the cell holding `0`. -/
example (G : S.Know) (l : Loc) :
    l ↦ hl_val(#0) ⊢ S.fupdAt G ⊤ ⊤ (S.inv cellN (cell l)) := by
  iintro Hl
  imod Sig.inv_alloc_open (G := G) (E := ⊤) cellN (cell l) with ⟨#I, Hclose⟩
  imod Hclose $$ [Hl] with -
  · iexists 0
    iexact Hl
  imodintro
  iexact I

/-- The invariant opens to the cell, at every knowledge. -/
example (G : S.Know) (l : Loc) :
    S.inv cellN (cell l) ⊢ S.fupdAt G ⊤ (⊤ \ ↑cellN)
      iprop((∃ n : Nat, l ↦ hl_val(#(n : Int))) ∗
        ((∃ n : Nat, l ↦ hl_val(#(n : Int))) -∗ S.fupdAt G (⊤ \ ↑cellN) ⊤ emp)) :=
  Sig.inv_acc (N := cellN) (p := cell l)

/-- A load from the cell, then one more: `iinv` opens the invariant around the atomic load, whose
step is the law `glwp_load`, paid by the bill `D` with two units of fuel. -/
theorem load_cell (G : S.Know) (i : ThreadId) (C : List ECtxItem) (D : OblIds) (l : Loc) :
    S.inv cellN (cell l) ∗ threadExpr i C hl(!#l + #1) ∗ thCarriers i D ∗ Obl.fuels D 2 ⊢
      S.lwpAt G i ⊤ hl(!#l + #1) fun v =>
        iprop(∃ n : Nat, ⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗
          thCarriers i D) := by
  iintro ⟨#Hinv, HT, HD, HF⟩
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF, HF'⟩
  lwp_bind hl(!#l)
  iinv Hinv with ⟨%n, Hl⟩ Hclose
  ihave Hpre := stepPre_nil i D $$ HD HF
  iapply glwp_load l (.own 1) hl_val(#(n : Int)) $$ [HT Hpre Hl]
  · iframe HT Hpre Hl
  iintro ⟨HT, ⟨HD, -⟩, Hl⟩
  imod Hclose $$ [Hl]
  · iexists n
    iexact Hl
  imodintro
  lwp_expr_simp
  lwp_pure
  iapply glwp_value
  iexists n
  iframe HT HD
  ipureintro
  rfl

/-! ## Saved propositions -/

/-- A saved proposition of the cell, discarded. -/
theorem saved_cell (G : S.Know) (l : Loc) :
    ⊢ |==> ∃ γ, S.savedProp G γ .discard iprop(∃ n : Nat, l ↦ hl_val(#(n : Int))) :=
  Sig.savedProp_alloc (cell l) .discard DFrac.valid_discard

/-- A saved proposition of the cell's invariant, whose code is a handle. -/
theorem saved_inv (G : S.Know) (l : Loc) :
    ⊢ |==> ∃ γ, S.savedProp G γ .discard (S.inv cellN (cell l)) :=
  Sig.savedProp_alloc (code(S.inv cellN (cell l))) .discard DFrac.valid_discard

/-- A whole saved proposition, written to the cell's invariant, then discarded. -/
theorem saved_write (G : S.Know) (l : Loc) :
    ⊢ |==> ∃ γ, S.savedProp G γ .discard (S.inv cellN (cell l)) := by
  imod Sig.savedProp_alloc (G := G) (cell l) (.own 1) DFrac.valid_own_one with ⟨%γ, H⟩
  imod Sig.savedProp_update (code(S.inv cellN (cell l))) $$ H with H
  imod savedProp_persist $$ H with H
  imodintro
  iexists γ
  iexact H

/-- Two saved propositions under one name agree. -/
example (G : S.Know) (γ : GName) (dq₁ dq₂ : DFrac) (P Q : S.iProp) :
    S.savedProp G γ dq₁ P ∗ S.savedProp G γ dq₂ Q ⊢ ⌜P = Q⌝ :=
  savedProp_agree

/-- Two halves, written together. -/
example (G : S.Know) (γ : GName) (l : Loc) (Q₁ Q₂ : S.iProp) :
    S.savedProp G γ (.own (1 : Qp).half) Q₁ ∗ S.savedProp G γ (.own (1 : Qp).half) Q₂ ⊢
      |==> (S.savedProp G γ (.own (1 : Qp).half) iprop(∃ n : Nat, l ↦ hl_val(#(n : Int))) ∗
        S.savedProp G γ (.own (1 : Qp).half) iprop(∃ n : Nat, l ↦ hl_val(#(n : Int)))) :=
  Sig.savedProp_update_halves (cell l)

/-! ## Stored updates -/

/-- The stored update that allocates the cell's invariant. -/
abbrev storedInv (l : Loc) : S.Claim :=
  S.storedUpdateClaim ⊤ ⊤ (code(S.inv cellN (cell l)))

/-- Known from the cell holding `0`: at every generated knowledge, the invariant is allocated. -/
theorem storedInv_known (l : Loc) : l ↦ hl_val(#0) ⊢ S.known (storedInv l) :=
  Sig.storedUpdate_intro _ fun G _ => cell_alloc G ⊤ l

/-- Run at what is known. -/
theorem storedInv_run (l : Loc) : S.known (storedInv l) ⊢ S.fupd ⊤ ⊤ (S.inv cellN (cell l)) :=
  Sig.storedUpdate_elim ⊤ ⊤ (code(S.inv cellN (cell l)))

/-- The stored update, run, then the invariant opened around a load. -/
theorem storedInv_load (i : ThreadId) (C : List ECtxItem) (D : OblIds) (l : Loc) :
    S.known (storedInv l) ∗ threadExpr i C hl(!#l + #1) ∗ thCarriers i D ∗ Obl.fuels D 2 ⊢
      S.lwp i ⊤ hl(!#l + #1) fun v =>
        iprop(∃ n : Nat, ⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗
          thCarriers i D) := by
  iintro ⟨Hu, H⟩
  iapply Sig.fupd_glwp
  imod storedInv_run l $$ Hu with #Hinv
  imodintro
  iapply load_cell S.known i C D l $$ [Hinv H]
  iframe H Hinv

end Variable

/-! ## Closed -/

example (l : Loc) : l ↦ hl_val(#0) ⊢ heapSig.fupd ⊤ ⊤ (heapSig.inv cellN (cell l)) :=
  cell_alloc heapSig.known ⊤ l

example (i : ThreadId) (C : List ECtxItem) (D : OblIds) (l : Loc) :
    heapSig.known (storedInv l) ∗ threadExpr i C hl(!#l + #1) ∗ thCarriers i D ∗
        Obl.fuels D 2 ⊢
      heapSig.lwp i ⊤ hl(!#l + #1) fun v =>
        iprop(∃ n : Nat, ⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗
          thCarriers i D) :=
  storedInv_load i C D l

end LantanaTest.HeapLang.Sig.Invariants

end
