/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticsHeap
public import Lantana.Extensions.ProgramLogic.WeakestPre.Link
public import LantanaTest.HeapLang.Tactics
public import LantanaTest.ProofMode.CofixLifting

/-! # Tests of HeapLang's laws and tactics at a call specification

At the closed base of `LantanaTest/HeapLang/Tactics.lean` and any call specification `J`, each
step of a program with an allocation, a store and a load keeps `J` and ends at the hypotheses
`g g`. The client of an operation given by triples, once (`client_spec`) and in a loop
(`reader_spec`), is in `LantanaTest/HeapLang/Tactics.lean`; here an implementation of the
operation, a load, meets its triples (`get_spec`), and both clients are closed against it into
a judgment against `∅` (`LCallSpec.plwp_close_triples`). -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.SpecRules

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open LantanaTest.HeapLang.Tactics (Base readSpec client_spec reader reader_spec)
open Ordinals (Ordinal)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Val} {r g : LConf Base GF Exp Val → iProp Base GF}
  {i : ThreadId} {E : NSet Name} {C : List ECtxItem}

/-! ## The heap at any specification -/

/-- An allocation, a store and a load, each in a context. -/
example (Φ : Val → iProp Base GF) :
    threadExpr i C hl(let x := ref(#1); x ← #2; !x) ∗ thCarriers i ∅ ∗
      (threadExpr i C hl(#2) -∗ Φ hl_val(#2))
      ⊢ glwp β d J r g i E hl(let x := ref(#1); x ← #2; !x) Φ := by
  iintro ⟨HT, HD, HΦ⟩
  ihave HF : Obl.fuels ∅ 10 $$ []
  · iapply Obl.fuels_empty
  lwp_alloc l with Hl
  guard_glwp_hyps g
  lwp_store
  guard_glwp_hyps g
  lwp_load
  guard_glwp_hyps g
  lwp_value
  imodintro
  iapply HΦ $$ HT

/-! ## Closing against an implementation -/

/-- An implementation of the operation: a load. -/
def get : Val := hl_val(λ x, !x)

/-- `get` meets the triples of `readSpec get`, at the mask `∅` and any `J`. -/
theorem get_spec (l : Loc) (v : Val) (C : List ECtxItem) :
    threadExpr i C hl(v(&get) #l) ∗ thCarriers i ∅ ∗ l ↦ v ⊢
      plwp β d J ⊥ i ∅ hl(v(&get) #l)
        (fun w => iprop(⌜w = v⌝ ∗ threadExpr i C (.ofVal v) ∗ thCarriers i ∅ ∗ l ↦ v)) := by
  iintro ⟨HT, HD, Hl⟩
  ihave HF : Obl.fuels ∅ 2 $$ []
  · iapply Obl.fuels_empty
  lwp_rec
  lwp_load
  lwp_value
  imodintro
  iframe
  ipureintro
  rfl

/-- The client of `get`, closed. -/
theorem client_closed (l : Loc) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(let y := #1 + #1; v(&get) #l + y) ∗ thCarriers i ∅ ∗
      l ↦ hl_val(#3) ∗ (threadExpr i C hl(#5) -∗ Φ hl_val(#5))
      ⊢ plwp β d ∅ ⊥ i E hl(let y := #1 + #1; v(&get) #l + y) Φ :=
  (client_spec (J := ∅) get l Φ).trans
    (LCallSpec.plwp_close_triples fun a _ => get_spec a.1 a.2.1 a.2.2)

/-- The loop over `get`, closed. -/
theorem reader_closed (l : Loc) (v : Val) (Φ : Val → iProp Base GF) :
    threadExpr i C hl(v(&(reader get)) #l) ∗ thCarriers i ∅ ∗ l ↦ v
      ⊢ plwp β d ∅ ⊥ i E hl(v(&(reader get)) #l) Φ :=
  (reader_spec (J := readSpec get ∪ ∅) get LCallSpec.le_union_left l v Φ).trans
    (LCallSpec.plwp_close_triples fun a _ => get_spec a.1 a.2.1 a.2.2)

end LantanaTest.HeapLang.SpecRules

end
