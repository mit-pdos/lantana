/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang
public import LantanaTest.ProgramLogic.Coind

/-! Tests for HeapLang's laws and step tactics at an arbitrary call specification `J`: a program
with an allocation, a store, a load, pure steps and binds, each step keeping `J` (`guard_lwp`); a
client of an operation `f` given by triples (`readSpec f`), which calls it in a context
(`lwp.CallSpec.lwp_call_triples`), and the same call in a loop by `lwp_coind`; both closed
against the implementation `get` of the operation (`get_implemented`, by a plain triple) into a
plain `lWP`. -/

namespace LantanaTest.HeapLang.SpecRules

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF] [HeapGS GF]
  [TemporalInterp Exp State Empty GF] [FairChoices Idx]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {C : List ECtxItem}
  {J : lwp.CallSpec Exp Val GF} {r g : lwp.Hyp Exp Val GF}

/-! ## The heap at any specification -/

/-- An allocation, a store and a load, each in a context. -/
example (Φ : Val → IProp GF) :
    threadExpr i C hl(let x := ref(#1); x ← #2; !x) ∗ thCarriers i ∅ ∗
      (threadExpr i C hl(#2) -∗ Φ hl_val(#2))
      ⊢ lWP[J]⟨r, g⟩ hl(let x := ref(#1); x ← #2; !x) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, HG, HΦ⟩
  ihave HF : Obl.fuels ∅ 10 $$ []
  · iapply Obl.fuels_empty
  lwp_bind hl(ref(#1))
  iapply lwp_alloc hl_val(#1) $$ [HT HG]
  · iframe HT
    iapply stepPre_nil $$ HG
    iapply Obl.fuels_empty
  iintro %l ⟨HT, ⟨HG, -⟩, Hl, -⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_pures
  guard_lwp_hyps g
  lwp_bind hl(#l ← #2)
  iapply lwp_store l hl_val(#1) hl_val(#2) $$ [HT HG Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG
    iapply Obl.fuels_empty
  iintro ⟨HT, ⟨HG, -⟩, Hl⟩
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_pures
  guard_lwp lWP[J]⟨g, g⟩ hl(!#l) @ s; i; E {{ Φ }}
  iapply lwp_load l (DFrac.own 1) hl_val(#2) $$ [HT HG Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG
    iapply Obl.fuels_empty
  iintro ⟨HT, -, -⟩
  iapply HΦ $$ HT

/-! ## An operation given by triples -/

/-- The operation `f #l` reads the location `l`, at any mask; the caller's token is in the
context `C`. -/
noncomputable abbrev readSpec (f : Val) : lwp.CallSpec Exp Val GF :=
  .triples (A := Loc × Val × List ECtxItem)
    (fun _ a i => iprop(threadExpr i a.2.2 hl(v(&f) #(a.1)) ∗ thCarriers i ∅ ∗ a.1 ↦ some a.2.1))
    (fun a => hl(v(&f) #(a.1))) (fun _ => ∅)
    (fun a i w => iprop(⌜w = a.2.1⌝ ∗ threadExpr i a.2.2 (.val a.2.1) ∗ thCarriers i ∅ ∗
      a.1 ↦ some a.2.1))

/-- A client that calls `f #l` in a context, with pure steps before and after the call, against
`readSpec f ∪ J`. -/
theorem client_spec (f : Val) (l : Loc) (Φ : Val → IProp GF) :
    threadExpr i C hl(let y := #1 + #1; v(&f) #l + y) ∗ thCarriers i ∅ ∗ l ↦ some hl_val(#3) ∗
      (threadExpr i C hl(#5) -∗ Φ hl_val(#5))
      ⊢ lWP[readSpec f ∪ J] hl(let y := #1 + #1; v(&f) #l + y) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, HG, Hl, HΦ⟩
  ihave HF : Obl.fuels ∅ 10 $$ []
  · iapply Obl.fuels_empty
  lwp_pures
  lwp_bind hl(v(&f) #l)
  iapply lwp.CallSpec.lwp_call_triples lwp.CallSpec.le_union_left (l, hl_val(#3), _)
    Std.LawfulSet.empty_subset rfl
  isplitl [HT HG Hl]
  · iframe
  iintro %w ⟨%hw, HT, HG, Hl⟩
  subst hw
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_pures
  guard_lwp lWP[readSpec f ∪ J] hl(#5) @ s; i; E {{ Φ }}
  iapply lwp_value'
  iapply HΦ $$ HT

/-- `rec loop x := f x; loop x`. -/
def reader (f : Val) : Val := hl_val(rec loop x := v(&f) x; loop x)

/-- The loop calls `f #l` forever, against any `J` that contains `readSpec f`. -/
theorem reader_spec (f : Val) (hJ : readSpec f ≤ J) (l : Loc) (v : Val) (Φ : Val → IProp GF) :
    threadExpr i C hl(v(&(reader f)) #l) ∗ thCarriers i ∅ ∗ l ↦ some v
      ⊢ lWP[J] hl(v(&(reader f)) #l) @ s; i; E {{ Φ }} := by
  iintro ⟨HT, HG, Hl⟩
  lwp_coind as IH
  ihave HF : Obl.fuels ∅ 3 $$ []
  · iapply Obl.fuels_empty
  unfold reader
  lwp_step
  lwp_expr_simp
  guard_lwp_hyps g
  lwp_bind hl(v(&f) #l)
  iapply lwp.CallSpec.lwp_call_triples hJ (l, v, _) Std.LawfulSet.empty_subset rfl
  isplitl [HT HG Hl]
  · iframe
  iintro %w ⟨%hw, HT, HG, Hl⟩
  subst hw
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step
  lwp_step
  lwp_expr_simp
  guard_lwp_hyps g
  iapply IH $$ HT HG Hl

/-! ## Closing against an implementation -/

/-- `get x := !x`. -/
def get : Val := hl_val(λ x, !x)

/-- `get` implements `readSpec get` against any `J`. -/
theorem get_spec (l : Loc) (v : Val) (C : List ECtxItem) :
    (threadExpr i C hl(v(&get) #l) : IProp GF) ∗ thCarriers i ∅ ∗ l ↦ some v ⊢
      lWP[J] hl(v(&get) #l) @ s; i; ∅
        {{ w, ⌜w = v⌝ ∗ threadExpr i C (.val v) ∗ thCarriers i ∅ ∗ l ↦ some v }} := by
  iintro ⟨HT, HG, Hl⟩
  ihave HF : Obl.fuels ∅ 1 $$ []
  · iapply Obl.fuels_empty
  unfold get
  lwp_step
  lwp_expr_simp
  iapply lwp_load l (DFrac.own 1) v $$ [HT HG Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG
    iapply Obl.fuels_empty
  iintro ⟨HT, ⟨HG, -⟩, Hl⟩
  iframe
  ipureintro
  rfl

/-- `get` implements `readSpec get`. -/
theorem get_implemented : (readSpec (GF := GF) get).Implemented s :=
  .triples fun _ a _ => get_spec a.1 a.2.1 a.2.2

/-- The client of `get`, closed. -/
theorem client_closed (l : Loc) (Φ : Val → IProp GF) :
    threadExpr i C hl(let y := #1 + #1; v(&get) #l + y) ∗ thCarriers i ∅ ∗
      l ↦ some hl_val(#3) ∗ (threadExpr i C hl(#5) -∗ Φ hl_val(#5))
      ⊢ lWP hl(let y := #1 + #1; v(&get) #l + y) @ s; i; E {{ Φ }} :=
  (client_spec (J := ∅) get l Φ).trans get_implemented.close_empty

/-- The loop over `get`, closed. -/
theorem reader_closed (l : Loc) (v : Val) (Φ : Val → IProp GF) :
    threadExpr i C hl(v(&(reader get)) #l) ∗ thCarriers i ∅ ∗ l ↦ some v
      ⊢ lWP hl(v(&(reader get)) #l) @ s; i; E {{ Φ }} :=
  (reader_spec get (lwp.CallSpec.le_refl _) l v Φ).trans get_implemented.close_empty

end LantanaTest.HeapLang.SpecRules
