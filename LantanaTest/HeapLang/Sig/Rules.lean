/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Standard
public import Lantana.HeapLang.Sig.Rules
public import Lantana.HeapLang.Tactics

/-! # Tests of the weakest precondition at a signature

At a variable signature: each rule of `Lantana/HeapLang/Sig/Rules.lean` once, and each tactic of
`Lantana/HeapLang/Tactics.lean` on a goal written with the words: `lwp_pure`, `lwp_pures`,
`lwp_bind`, `lwp_expr_simp` and `lwp_cofix` at `S.glwpAt G r g`, `S.lwpAt G` and `S.lwp`; at
`heapSig`, the same rules apply closed. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Rules
open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open Iris.ProgramLogic.ToVal (ofVal)

section Variable
variable {S : Sig} {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} {i : ThreadId}
  {E : NSet Name} {C : List ECtxItem} {D : OblIds} {e : Exp} {Φ Ψ : Val → S.iProp}

/-! ## The rules -/

example : S.lwpAt G i E e Φ ⊢ S.glwpAt G r g i E e Φ := Sig.glwp_of_lwp

example : S.glwpAt G r g i E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ S.glwpAt G r g i E e Ψ := by
  iintro ⟨H, HK⟩
  iapply Sig.glwp_wand $$ H HK

example (h : ∀ v, Φ v ⊢ Ψ v) : S.lwp i E e Φ ⊢ S.lwp i E e Ψ := Sig.glwp_mono h

example : S.glwpAt G r g i E e (fun v => S.fupdAt G E E (Φ v)) ⊢ S.glwpAt G r g i E e Φ :=
  Sig.glwp_fupd

example : S.fupdAt G E E (S.glwpAt G r g i E e Φ) ⊢ S.glwpAt G r g i E e Φ := Sig.fupd_glwp

example : S.glwpAt G r g i E e (fun v => S.mupdAt G E E (Φ v)) ⊢ S.glwpAt G r g i E e Φ :=
  Sig.glwp_mupd

example : S.mupd E E (S.lwp i E e Φ) ⊢ S.lwp i E e Φ := Sig.mupd_glwp

/-! ## The tactics at the words -/

/-- `lwp_pure` at `S.glwpAt G r g`, and the law of a value after it. -/
example :
    threadExpr i C hl(#1 + #1) ∗ thCarriers i D ∗ Obl.fuels D 1 ∗
      (threadExpr i C hl(#2) -∗ thCarriers i D -∗ Φ hl_val(#2)) ⊢
      S.glwpAt G r g i E hl(#1 + #1) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pure
  iapply glwp_value
  iapply H $$ HT HD

/-- `lwp_pures` at `S.lwpAt G`. -/
example :
    threadExpr i C hl(v(λ x, if x ≤ #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Obl.fuels D 5 ∗ (threadExpr i C hl(#3) -∗ Φ hl_val(#3)) ⊢
      S.lwpAt G i E hl(v(λ x, if x ≤ #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_pures
  iapply glwp_value
  iapply H $$ HT

/-- `lwp_bind` at `S.lwp`: the bound expression returns, and the token is in step with the
continuation again. -/
example :
    threadExpr i C hl((#1 + #1) + #3) ∗ thCarriers i D ∗ Obl.fuels D 2 ∗
      (threadExpr i C hl(#5) -∗ Φ hl_val(#5)) ⊢
      S.lwp i E hl((#1 + #1) + #3) Φ := by
  iintro ⟨HT, HD, HF, H⟩
  lwp_bind hl(#1 + #1)
  lwp_pure
  iapply glwp_value
  lwp_pure
  iapply glwp_value
  iapply H $$ HT

/-- `lwp_expr_simp` at `S.glwpAt G r g`: the substitution and the arithmetic are computed in the
goal and in the token. -/
example :
    threadExpr i C (Exp.subst (.named "x") hl_val(#2) hl(x + #((1 + 1 : Int)))) ∗
      (threadExpr i C hl(#2 + #2) -∗ S.glwpAt G r g i E hl(#2 + #2) Φ) ⊢
      S.glwpAt G r g i E (Exp.subst (.named "x") hl_val(#2) hl(x + #((1 + 1 : Int)))) Φ := by
  iintro ⟨HT, H⟩
  lwp_expr_simp
  iapply H $$ HT

/-- A loop that counts for ever, by `lwp_cofix` at `S.lwpAt G`: its bill is empty, so the fuel of
each round comes from nothing. -/
theorem counter_lwpAt (n : Int) :
    threadExpr i C hl(v(rec loop x := loop (x + #1)) #n) ∗ thCarriers i ∅ ⊢
      S.lwpAt G i E hl(v(rec loop x := loop (x + #1)) #n) Φ := by
  iintro ⟨HT, HD⟩
  lwp_cofix as IH generalizing %n
  ihave HF : Obl.fuels ∅ 2 $$ []
  · iapply Obl.fuels_empty
  lwp_pures
  iapply IH $$ %(n + 1) HT HD

end Variable

/-! ## Closed -/

example (G : heapSig.Know) (i : ThreadId) (E : NSet Name) (e : Exp) (Φ : Val → heapSig.iProp) :
    heapSig.lwpAt G i E e Φ ⊢ heapSig.glwpAt G noHyp noHyp i E e Φ :=
  Sig.glwp_of_lwp

example (i : ThreadId) (C : List ECtxItem) (n : Int) (Φ : Val → heapSig.iProp) :
    threadExpr i C hl(v(rec loop x := loop (x + #1)) #n) ∗ thCarriers i ∅ ⊢
      heapSig.lwp i ⊤ hl(v(rec loop x := loop (x + #1)) #n) Φ :=
  counter_lwpAt n

end LantanaTest.HeapLang.Sig.Rules

end
