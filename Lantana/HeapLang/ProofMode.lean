/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws

/-! # Proof-mode support for HeapLang: the step tactics

The instance searches `PureExecCtx` (the pure redex of an expression) and `InCtx` (a
subexpression in evaluation position), `PureExec` instances with computed results, the lemmas
`tac_lwp_pure`, `tac_lwp_step` and `tac_lwp_bind`, and the tactics `lwp_pure`, `lwp_step`,
`lwp_bind`, `lwp_expr_simp`, `lwp_expr_eval` and `lwp_pures`, on goals `lWP[J]⟨r, g⟩ e`; a step
leaves `lWP[J]⟨g, g⟩ e'`, so a plain goal stays plain. See `docs/program-logic.md`, §5.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana Iris.ProgramLogic
open Iris.ProgramLogic.Language (PureExec)

/-- `e` reaches `e'` by `n` pure steps of its redex, under `φ`: the redex is found in the
evaluation context of `e` by instance search. -/
class PureExecCtx (φ : outParam Prop) (n : outParam Nat) (e : Exp) (e' : outParam Exp) :
    Prop where
  pureExecCtx : PureExec φ n e e'

/-- The items of HeapLang's contexts (for `simp`). -/
theorem fillItem_eq (Ki : ECtxItem) (e : Exp) : EctxItemLanguage.fillItem Ki e = Ki.fill e := rfl

namespace PureExecCtx

/-- The redex itself. -/
instance (priority := low) ofPureExec {φ : Prop} {n : Nat} {e e' : Exp} [h : PureExec φ n e e'] :
    PureExecCtx φ n e e' :=
  ⟨h⟩

/-- The redex is inside the item `Ki`. -/
theorem fillItem {φ : Prop} {n : Nat} {e e' : Exp} (Ki : ECtxItem) (h : PureExecCtx φ n e e') :
    PureExecCtx φ n (Ki.fill e) (Ki.fill e') :=
  ⟨Language.pureExec_fill (fill [Ki]) h.pureExecCtx⟩

variable {φ : Prop} {n : Nat} {e e' e₀ e₁ e₂ : Exp} {v v₁ v₂ : Val}

instance appR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.app e₁ e) (.app e₁ e') :=
  fillItem (.appR e₁) h
instance appL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.app e (.ofVal v₂)) (.app e' (.ofVal v₂)) :=
  fillItem (.appL v₂) h
instance unOp {op : UnOp} [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.unOp op e) (.unOp op e') :=
  fillItem (.unOp op) h
instance binOpR {op : BinOp} [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.binOp op e₁ e) (.binOp op e₁ e') :=
  fillItem (.binOpR op e₁) h
instance binOpL {op : BinOp} [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.binOp op e (.ofVal v₂)) (.binOp op e' (.ofVal v₂)) :=
  fillItem (.binOpL op v₂) h
instance «if» [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.if e e₁ e₂) (.if e' e₁ e₂) :=
  fillItem (.if e₁ e₂) h
instance pairR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.pair e₁ e) (.pair e₁ e') :=
  fillItem (.pairR e₁) h
instance pairL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.pair e (.ofVal v₂)) (.pair e' (.ofVal v₂)) :=
  fillItem (.pairL v₂) h
instance fst [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.fst e) (.fst e') :=
  fillItem .fst h
instance snd [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.snd e) (.snd e') :=
  fillItem .snd h
instance injL [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.injL e) (.injL e') :=
  fillItem .injL h
instance injR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.injR e) (.injR e') :=
  fillItem .injR h
instance case [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.case e e₁ e₂) (.case e' e₁ e₂) :=
  fillItem (.case e₁ e₂) h
instance allocNR [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.allocN e₁ e) (.allocN e₁ e') :=
  fillItem (.allocNR e₁) h
instance allocNL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.allocN e (.ofVal v₂)) (.allocN e' (.ofVal v₂)) :=
  fillItem (.allocNL v₂) h
instance free [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.free e) (.free e') :=
  fillItem .free h
instance load [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.load e) (.load e') :=
  fillItem .load h
instance storeR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.store e₁ e) (.store e₁ e') :=
  fillItem (.storeR e₁) h
instance storeL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.store e (.ofVal v₂)) (.store e' (.ofVal v₂)) :=
  fillItem (.storeL v₂) h
instance xchgR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.xchg e₁ e) (.xchg e₁ e') :=
  fillItem (.xchgR e₁) h
instance xchgL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.xchg e (.ofVal v₂)) (.xchg e' (.ofVal v₂)) :=
  fillItem (.xchgL v₂) h
instance cmpXchgR [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.cmpXchg e₀ e₁ e) (.cmpXchg e₀ e₁ e') :=
  fillItem (.cmpXchgR e₀ e₁) h
instance cmpXchgM [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.cmpXchg e₀ e (.ofVal v₂)) (.cmpXchg e₀ e' (.ofVal v₂)) :=
  fillItem (.cmpXchgM e₀ v₂) h
instance cmpXchgL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.cmpXchg e (.ofVal v₁) (.ofVal v₂)) (.cmpXchg e' (.ofVal v₁) (.ofVal v₂)) :=
  fillItem (.cmpXchgL v₁ v₂) h
instance faaR [h : PureExecCtx φ n e e'] : PureExecCtx φ n (.faa e₁ e) (.faa e₁ e') :=
  fillItem (.faaR e₁) h
instance faaL [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.faa e (.ofVal v₂)) (.faa e' (.ofVal v₂)) :=
  fillItem (.faaL v₂) h
instance label {t : String} [h : PureExecCtx φ n e e'] :
    PureExecCtx φ n (.label t e) (.label t e') :=
  fillItem (.label t) h

end PureExecCtx

/-! ### Operations with a computed result

The instances that `PureExecCtx` finds for the common operations. -/

section Ops

variable {b : Bool} {n₁ n₂ : Int}

/-- `~#b`. -/
instance instPureExecNegBool :
    PureExec True 1 (Exp.unOp .neg (.ofVal (.lit (.bool b)))) (.ofVal (.lit (.bool !b))) :=
  ⟨fun _ => (instPureExecUnOp (op := .neg) (v := .lit (.bool b))
    (v' := .lit (.bool !b))).pureExec rfl⟩

/-- `#n₁ + #n₂`. -/
instance instPureExecPlusInt :
    PureExec True 1 (Exp.binOp .plus (.ofVal (.lit (.int n₁))) (.ofVal (.lit (.int n₂))))
      (.ofVal (.lit (.int (n₁ + n₂)))) :=
  ⟨fun _ => (instPureExecBinOp (op := .plus) (v1 := .lit (.int n₁)) (v2 := .lit (.int n₂))
    (v' := .lit (.int (n₁ + n₂)))).pureExec rfl⟩

/-- `#n₁ - #n₂`. -/
instance instPureExecMinusInt :
    PureExec True 1 (Exp.binOp .minus (.ofVal (.lit (.int n₁))) (.ofVal (.lit (.int n₂))))
      (.ofVal (.lit (.int (n₁ - n₂)))) :=
  ⟨fun _ => (instPureExecBinOp (op := .minus) (v1 := .lit (.int n₁)) (v2 := .lit (.int n₂))
    (v' := .lit (.int (n₁ - n₂)))).pureExec rfl⟩

/-- `#n₁ ≤ #n₂`. -/
instance instPureExecLeInt :
    PureExec True 1 (Exp.binOp .le (.ofVal (.lit (.int n₁))) (.ofVal (.lit (.int n₂))))
      (.ofVal (.lit (.bool (decide (n₁ ≤ n₂))))) :=
  ⟨fun _ => (instPureExecBinOp (op := .le) (v1 := .lit (.int n₁)) (v2 := .lit (.int n₂))
    (v' := .lit (.bool (decide (n₁ ≤ n₂))))).pureExec rfl⟩

/-- `#n₁ < #n₂`. -/
instance instPureExecLtInt :
    PureExec True 1 (Exp.binOp .lt (.ofVal (.lit (.int n₁))) (.ofVal (.lit (.int n₂))))
      (.ofVal (.lit (.bool (decide (n₁ < n₂))))) :=
  ⟨fun _ => (instPureExecBinOp (op := .lt) (v1 := .lit (.int n₁)) (v2 := .lit (.int n₂))
    (v' := .lit (.bool (decide (n₁ < n₂))))).pureExec rfl⟩

end Ops

/-- `e'` is a subexpression of `e` in evaluation position, `e = fill K e'`, found by instance
search. -/
class InCtx (e' : Exp) (e : Exp) (K : outParam (List ECtxItem)) : Prop where
  eq_fill : fill K e' = e

namespace InCtx

/-- The subexpression itself. -/
instance (priority := high) refl {e : Exp} : InCtx e e [] := ⟨rfl⟩

/-- The subexpression is inside the item `Ki`. -/
theorem fillItem {e' e : Exp} {K : List ECtxItem} (Ki : ECtxItem) (h : InCtx e' e K) :
    InCtx e' (Ki.fill e) (K ++ [Ki]) :=
  ⟨by rw [EctxItemLanguage.fill_append, ← h.eq_fill]; rfl⟩

variable {e e' e₀ e₁ e₂ : Exp} {K : List ECtxItem} {v₁ v₂ : Val}

instance appR [h : InCtx e' e K] : InCtx e' (.app e₁ e) (K ++ [.appR e₁]) :=
  fillItem (.appR e₁) h
instance appL [h : InCtx e' e K] : InCtx e' (.app e (.ofVal v₂)) (K ++ [.appL v₂]) :=
  fillItem (.appL v₂) h
instance unOp {op : UnOp} [h : InCtx e' e K] : InCtx e' (.unOp op e) (K ++ [.unOp op]) :=
  fillItem (.unOp op) h
instance binOpR {op : BinOp} [h : InCtx e' e K] :
    InCtx e' (.binOp op e₁ e) (K ++ [.binOpR op e₁]) :=
  fillItem (.binOpR op e₁) h
instance binOpL {op : BinOp} [h : InCtx e' e K] :
    InCtx e' (.binOp op e (.ofVal v₂)) (K ++ [.binOpL op v₂]) :=
  fillItem (.binOpL op v₂) h
instance «if» [h : InCtx e' e K] : InCtx e' (.if e e₁ e₂) (K ++ [.if e₁ e₂]) :=
  fillItem (.if e₁ e₂) h
instance pairR [h : InCtx e' e K] : InCtx e' (.pair e₁ e) (K ++ [.pairR e₁]) :=
  fillItem (.pairR e₁) h
instance pairL [h : InCtx e' e K] : InCtx e' (.pair e (.ofVal v₂)) (K ++ [.pairL v₂]) :=
  fillItem (.pairL v₂) h
instance fst [h : InCtx e' e K] : InCtx e' (.fst e) (K ++ [.fst]) := fillItem .fst h
instance snd [h : InCtx e' e K] : InCtx e' (.snd e) (K ++ [.snd]) := fillItem .snd h
instance injL [h : InCtx e' e K] : InCtx e' (.injL e) (K ++ [.injL]) := fillItem .injL h
instance injR [h : InCtx e' e K] : InCtx e' (.injR e) (K ++ [.injR]) := fillItem .injR h
instance case [h : InCtx e' e K] : InCtx e' (.case e e₁ e₂) (K ++ [.case e₁ e₂]) :=
  fillItem (.case e₁ e₂) h
instance allocNR [h : InCtx e' e K] : InCtx e' (.allocN e₁ e) (K ++ [.allocNR e₁]) :=
  fillItem (.allocNR e₁) h
instance allocNL [h : InCtx e' e K] : InCtx e' (.allocN e (.ofVal v₂)) (K ++ [.allocNL v₂]) :=
  fillItem (.allocNL v₂) h
instance free [h : InCtx e' e K] : InCtx e' (.free e) (K ++ [.free]) := fillItem .free h
instance load [h : InCtx e' e K] : InCtx e' (.load e) (K ++ [.load]) := fillItem .load h
instance storeR [h : InCtx e' e K] : InCtx e' (.store e₁ e) (K ++ [.storeR e₁]) :=
  fillItem (.storeR e₁) h
instance storeL [h : InCtx e' e K] : InCtx e' (.store e (.ofVal v₂)) (K ++ [.storeL v₂]) :=
  fillItem (.storeL v₂) h
instance xchgR [h : InCtx e' e K] : InCtx e' (.xchg e₁ e) (K ++ [.xchgR e₁]) :=
  fillItem (.xchgR e₁) h
instance xchgL [h : InCtx e' e K] : InCtx e' (.xchg e (.ofVal v₂)) (K ++ [.xchgL v₂]) :=
  fillItem (.xchgL v₂) h
instance cmpXchgR [h : InCtx e' e K] :
    InCtx e' (.cmpXchg e₀ e₁ e) (K ++ [.cmpXchgR e₀ e₁]) :=
  fillItem (.cmpXchgR e₀ e₁) h
instance cmpXchgM [h : InCtx e' e K] :
    InCtx e' (.cmpXchg e₀ e (.ofVal v₂)) (K ++ [.cmpXchgM e₀ v₂]) :=
  fillItem (.cmpXchgM e₀ v₂) h
instance cmpXchgL [h : InCtx e' e K] :
    InCtx e' (.cmpXchg e (.ofVal v₁) (.ofVal v₂)) (K ++ [.cmpXchgL v₁ v₂]) :=
  fillItem (.cmpXchgL v₁ v₂) h
instance faaR [h : InCtx e' e K] : InCtx e' (.faa e₁ e) (K ++ [.faaR e₁]) :=
  fillItem (.faaR e₁) h
instance faaL [h : InCtx e' e K] : InCtx e' (.faa e (.ofVal v₂)) (K ++ [.faaL v₂]) :=
  fillItem (.faaL v₂) h
instance label {t : String} [h : InCtx e' e K] : InCtx e' (.label t e) (K ++ [.label t]) :=
  fillItem (.label t) h

end InCtx

section Tactic

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS] [HeapGS_gen Lv GS]
  [TemporalInterp_gen Exp State Empty PROP] [FairChoices Idx]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {C : List ECtxItem}
  {J : lwp.CallSpec_gen Exp Val PROP} {r g : lwp.Hyp_gen Exp Val PROP}

/-- The `n` pure steps of the redex of `e`, paid with `n` of the `n + m` units of fuel of the
bill `G`. -/
theorem tac_lwp_pure {e e' : Exp} {φ : Prop} {n : Nat} [hpe : PureExecCtx φ n e e'] (hφ : φ)
    (hn : 0 < n) (Φ : Val → PROP) :
    threadExpr i C e ⊢
      (∃ (G : OblIds) (m : Nat) (R : OblIds),
        (thCarriers i G ∗ Obl.fuels G ((n + m : Nat) : Measure) ∗ Wit.layers R) ∗
        (thCarriers i G -∗ Obl.fuels G (m : Measure) -∗ Wit.creds R -∗
          threadExpr i C e' -∗ |={E}=>m lWP[J]⟨g, g⟩ e' @ s; i; E {{ Φ }})) -∗
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  haveI := hpe.pureExecCtx
  iintro HT ⟨%G, %m, %R, ⟨HG, HF, HR⟩, H⟩
  icases Obl.fuels_add n m G $$ HF with ⟨HF, HFm⟩
  iapply lwp_pure_step n e e' φ Φ hφ hn
  iframe HT HG HF HR
  iintro HT HG HW
  iapply H $$ HG HFm HW HT

/-- Binding the subexpression `e'` of `e = fill K e'`: the token moves `K` into its context. -/
theorem tac_lwp_bind (e' : Exp) {e : Exp} {K : List ECtxItem} [h : InCtx e' e K]
    (Φ : Val → PROP) :
    threadExpr i C e ⊢
      (threadExpr i (K ++ C) e' -∗
        lWP[J]⟨r, g⟩ e' @ s; i; E
          {{ v, lWP[J]⟨r, g⟩ (fill K (Exp.ofVal v : Exp)) @ s; i; E {{ Φ }} }}) -∗
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro HT H
  rw [← h.eq_fill]
  iapply lwp_bind_fill K
  iapply H
  iapply (threadExpr_fill i C K e').mp $$ HT

end Tactic

/-! ### The bookkeeping of a step -/

section Steps

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]

/-- The precondition of a step without witnesses. -/
theorem stepPre_nil {Idx : Type} [ModelGS_gen Idx GS] (i : ThreadId) (G : OblIds) :
    thCarriers i G ⊢ Obl.fuels G ((1 : Nat) : Measure) -∗ stepPre (PROP := PROP) i G ∅ := by
  iintro HG HF
  simp only [stepPre]
  iframe HG HF
  iapply Wit.layers_empty

/-- The precondition of a step that observes the witness `k` (of layer `ℓ`). -/
theorem stepPre_wit {Idx : Type} [ModelGS_gen Idx GS] (i : ThreadId) (G : OblIds) (k : OblId)
    (ℓ : Layer) :
    thCarriers i G ⊢ Obl.fuels G ((1 : Nat) : Measure) -∗ Wit.layer k ℓ -∗
      stepPre (PROP := PROP) i G {k} := by
  iintro HG HF Hk
  simp only [stepPre]
  iframe HG HF
  iapply Wit.layers_singleton k ℓ $$ Hk

variable {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS] [HeapGS_gen Lv GS]
  [TemporalInterp_gen Exp State Empty PROP]
  [FairChoices Idx]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {C : List ECtxItem}
  {J : lwp.CallSpec_gen Exp Val PROP} {r g : lwp.Hyp_gen Exp Val PROP}

/-- One pure step of the redex of `e` that observes no witness, paid with one of the `m + 1`
units of fuel of the bill `G`. -/
theorem tac_lwp_step {e e' : Exp} {φ : Prop} [PureExecCtx φ 1 e e'] (hφ : φ)
    (Φ : Val → PROP) {G : OblIds} {m : Nat} :
    threadExpr i C e ⊢ thCarriers i G -∗ Obl.fuels G ((m + 1 : Nat) : Measure) -∗
      (thCarriers i G -∗ Obl.fuels G (m : Measure) -∗ threadExpr i C e' -∗
        |={E}=>m lWP[J]⟨g, g⟩ e' @ s; i; E {{ Φ }}) -∗
      lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }} := by
  iintro HT HG HF H
  iapply tac_lwp_pure hφ Nat.one_pos Φ $$ HT
  iexists G, m, ∅
  isplitl [HG HF]
  · rw [Nat.add_comm 1 m]
    iframe HG HF
    iapply Wit.layers_empty
  iintro HG HF - HT
  iapply H $$ HG HF HT

end Steps

/-- `lwp_pure H`: a pure step of the redex of the goal `lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`, with the
token `H : threadExpr i C e`.  The pure condition is tried with `trivial` and `decide`, else left
as the first goal; the goal left is the existential premise of `tac_lwp_pure`, whose judgment is
at `⟨g, g⟩`. -/
syntax (name := lwpPure) "lwp_pure " colGt ident : tactic

macro_rules
  | `(tactic| lwp_pure $H:ident) =>
    `(tactic| (iapply tac_lwp_pure ?hφ (by decide) $$ $H:ident
               try case hφ => first | trivial | decide))

/-- `lwp_step H HG HF`: one pure step, observing no witness, of the redex of the goal
`lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`, with the token `H : threadExpr i C e`, the bill
`HG : thCarriers i G` and its fuel `HF : Obl.fuels G ((m + 1 : Nat) : Measure)` (or a numeral),
which come back under their names, `HF` with `m` units; the goal becomes
`lWP[J]⟨g, g⟩ e' @ s; i; E {{ Φ }}`. -/
syntax (name := lwpStep) "lwp_step " colGt ident ppSpace colGt ident ppSpace colGt ident : tactic

macro_rules
  | `(tactic| lwp_step $H:ident $HG:ident $HF:ident) =>
    `(tactic| (iapply tac_lwp_step ?hφ $$ $H:ident $HG:ident $HF:ident
               try case hφ => first | trivial | decide
               iintro $HG:ident $HF:ident $H:ident
               imodintro))

/-- `lwp_bind e' H`: focus on the subexpression `e'` of the goal `lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`;
the token `H : threadExpr i C e` becomes `H : threadExpr i (K ++ C) e'`. -/
syntax (name := lwpBind) "lwp_bind " colGt term:max ppSpace colGt ident : tactic

macro_rules
  | `(tactic| lwp_bind $e $H:ident) =>
    `(tactic| (iapply tac_lwp_bind $e $$ $H:ident; iintro $H:ident))

/-- `lwp_expr_simp`: computes the substitutions, the contexts `fill K e` and the negations `!b` of
the goal, and writes its values as `Exp.ofVal v`, the form that the step tactics expect. -/
macro "lwp_expr_simp" : tactic =>
  `(tactic| (
    simp (config := {decide := true}) only
      [Exp.subst, Exp.substStr, Exp.ofVal, ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append, EctxItemLanguage.fill_append, EctxItemLanguage.fill_nil,
        EctxItemLanguage.fill_cons, fillItem_eq, ECtxItem.fill, Bool.not_true, Bool.not_false]
    try simp only [val_to_ofVal]))

/-! ## Finding the hypotheses of a step

The tactics above without hypothesis names, which find the token, the bill and the fuel in the
context by their shape, and `lwp_pures`. -/

/-- Computes `v₁ == v₂` on closed values by evaluation. -/
simproc_decl reduceValBEq (@BEq.beq Val _ _ _) := fun e => do
  unless e.isAppOfArity ``BEq.beq 4 do return .continue
  if e.hasFVar || e.hasMVar then return .continue
  let r ← Lean.Meta.whnfD e
  if r.isConstOf ``true || r.isConstOf ``false then return .done { expr := r }
  return .continue

/-- `lwp_expr_eval`: `lwp_expr_simp` that also computes the comparisons `v₁ == v₂` of closed
values, `decide` of decided propositions and the arithmetic of integer literals. -/
macro "lwp_expr_eval" : tactic =>
  `(tactic| (
    simp (config := {decide := true}) only
      [Exp.subst, Exp.substStr, Exp.ofVal, ↓reduceIte, List.nil_append, List.append_nil,
        List.cons_append, EctxItemLanguage.fill_append, EctxItemLanguage.fill_nil,
        EctxItemLanguage.fill_cons, fillItem_eq, ECtxItem.fill, Bool.not_true, Bool.not_false,
        reduceValBEq, _root_.decide_true, _root_.decide_false, Int.reduceAdd, Int.reduceSub,
        Int.reduceMul, Int.reduceNeg]
    try simp only [val_to_ofVal]))

section AutoStep

open Lean Elab Tactic Meta

/-- The parsed proof-mode goal `lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`, its thread `i` and its
expression `e`. -/
meta def lwpGoal? (goal : Expr) : MetaM (Option (IrisGoal × Expr × Expr)) := do
  let some ig := parseIrisGoal? (← instantiateMVars goal) | return none
  let g := ig.goal.consumeMData
  unless g.isAppOfArity ``Lwp.lwp 16 do return none
  return some (ig, g.getArg! 12, g.getArg! 14)

/-- `a` and `b` are equal up to reducible unfolding (no metavariable is assigned). -/
meta def eqReducible (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducible <| isDefEq a b

/-- The last `k` arguments of an application of the constant `c`. -/
meta def lastArgs? (ty : Expr) (c : Name) (k : Nat) : Option (Array Expr) :=
  if ty.getAppFn.isConstOf c && ty.getAppNumArgs ≥ k then
    some (ty.getAppArgs.extract (ty.getAppNumArgs - k) ty.getAppNumArgs)
  else none

/-- The name and type of the most recent spatial hypothesis whose type satisfies `p`. -/
meta def findSpatialHyp {u : Lean.Level} {prop bi e : Expr} (hyps : @Hyps u prop bi e)
    (p : Expr → MetaM Bool) : MetaM (Option (Name × Expr)) := do
  let r ← hyps.findM? fun _ _ b ty => do
    if isTrue b then return false
    p ty.consumeMData
  return r.map fun (n, _, _, ty) => (n, ty.consumeMData)

/-- The token `threadExpr i C e` of the thread `i` with the expression `e`: its name and its
context `C`.  `eqI` compares the threads, by default up to reducible unfolding. -/
meta def findToken (tac : String) {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀)
    (i e : Expr) (eqI : Expr → Expr → MetaM Bool := eqReducible) : MetaM (Name × Expr) := do
  let some (n, ty) ← findSpatialHyp hyps fun ty => do
      let some #[i', _, e'] := lastArgs? ty ``threadExpr 3 | return false
      eqI i' i <&&> eqReducible e' e
    | throwError "{tac}: no hypothesis threadExpr {i} _{indentExpr e}\n(the token of the thread)"
  return (n, ty.getAppArgs[ty.getAppNumArgs - 2]!)

/-- The bill `thCarriers i G` of the thread `i` (also written `Par.bill (.thread i) G`): its name
and `G`.  `eqI` compares the threads, by default up to reducible unfolding. -/
meta def findBill (tac : String) {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀)
    (i : Expr) (eqI : Expr → Expr → MetaM Bool := eqReducible) : MetaM (Name × Expr) := do
  let some (n, ty) ← findSpatialHyp hyps fun ty => do
      let some #[i', _] := lastArgs? (← whnfR ty) ``Th.carriers 2 | return false
      eqI i' i
    | throwError "{tac}: no hypothesis thCarriers {i} _ (the bill of the thread)"
  return (n, (← whnfR ty).getAppArgs.back!)

/-- The names of the hypotheses of a step: the token, the bill and its fuel. -/
structure StepHyps where
  token : Name
  bill : Name
  fuel : Name

/-- The token of the thread `i` with the expression `e` in the goal `ig`, its bill
`thCarriers i G` and the fuel `Obl.fuels G n` of the bill. -/
meta def findStepHyps (tac : String) (ig : IrisGoal) (i e : Expr) : MetaM StepHyps := do
  let (token, _) ← findToken tac ig.hyps i e
  let (bill, G) ← findBill tac ig.hyps i
  let some (fuel, _) ← findSpatialHyp ig.hyps fun ty => do
      let some #[G', _] := lastArgs? ty ``Obl.fuels 2 | return false
      eqReducible G' G
    | throwError "{tac}: no hypothesis Obl.fuels {G} _ (the fuel of the bill of the thread)"
  return { token, bill, fuel }

/-- `e` is a value: `Exp.val v` (`Exp.ofVal v`) up to instance unfolding. -/
meta def isValExp (e : Expr) : MetaM Bool :=
  return (← withTransparency .instances <| whnf e).isAppOf ``Exp.val

/-- `e` has something for `lwp_expr_eval` to compute: a substitution, a context, a negation, a
comparison, a `decide` or an arithmetic operation. -/
meta def needsEval (e : Expr) : Bool :=
  (e.find? fun x => x.isConst && [``Exp.subst, ``EvContext.fill, ``EctxItemLanguage.fillItem,
    ``ECtxItem.fill, ``BEq.beq, ``not, ``Decidable.decide, ``HAdd.hAdd, ``HSub.hSub,
    ``HMul.hMul, ``Neg.neg].contains x.constName!).isSome

/-- The pure condition `φ` and the result `e'` of the one-step pure redex of `e`
(`PureExecCtx φ 1 e e'`). -/
meta def findPureRedex? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let φ ← mkFreshExprMVar (mkSort .zero)
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let e' ← mkFreshExprMVar (mkConst ``Exp)
  let some _ ← synthInstance? (mkAppN (mkConst ``PureExecCtx) #[φ, n, e, e']) | return none
  unless (← whnfD (← instantiateMVars n)).rawNatLit? == some 1 do return none
  return some (← instantiateMVars φ, ← instantiateMVars e')

/-- The pure condition `φ` is proved by `trivial` or `decide` (nothing is assigned). -/
meta def provesPureCond (φ : Expr) : TacticM Bool := withMainContext do
  if φ.hasMVar then return false
  let saved ← saveState
  let m ← mkFreshExprMVar φ
  let ok ← try
      let gs ← Term.withoutErrToSorry <| Tactic.run m.mvarId! <|
        evalTactic (← `(tactic| first | trivial | decide))
      pure gs.isEmpty
    catch _ => pure false
  saved.restore
  return ok

/-- What a step finds in the main goal; `H` holds the hypotheses that pay for a step. -/
inductive StepView (H : Type) where
  /-- The goal is not an `lWP` of the proof mode. -/
  | notLwp
  /-- The expression is a value. -/
  | value
  /-- The expression `e` has no one-step pure redex. -/
  | noRedex (e : Expr)
  /-- A pure step to `e'` with the pure condition `φ`, and the hypotheses that pay for it. -/
  | step (φ e' : Expr) (hyps : H)

/-- The view of the main goal for the tactic `tac`; `find tac ig i e` finds the hypotheses that
pay for a step of the thread `i` with the expression `e` in the goal `ig`.  With `eval`, an
expression without redex is computed with `lwp_expr_eval` first (once) if it has something to
compute. -/
meta partial def stepView {H : Type} (find : String → IrisGoal → Expr → Expr → MetaM H)
    (tac : String) (eval : Bool := true) : TacticM (StepView H) := withMainContext do
  let some (ig, i, e) ← lwpGoal? (← getMainTarget) | return .notLwp
  if ← isValExp e then return .value
  match ← findPureRedex? e with
  | some (φ, e') => return .step φ e' (← find tac ig i e)
  | none =>
    if eval && needsEval e then
      let done ← try
          evalTactic (← `(tactic| lwp_expr_eval))
          pure true
        catch _ => pure false
      if done then return ← stepView find tac (eval := false)
    return .noRedex e

/-- The reason why the view `v` is not a step, as an error of the tactic `tac`. -/
meta def throwNoStep {α H : Type} (tac : String) : StepView H → TacticM α
  | .notLwp => throwError "{tac}: the goal is not an lWP of the proof mode"
  | .value => throwError "{tac}: the expression is a value"
  | .noRedex e => throwError "{tac}: no one-step pure redex in{indentExpr e}"
  | .step φ _ _ => throwError "{tac}: the pure condition{indentExpr φ}\nis not proved by trivial \
      or decide"

/-- One pure step, as the tactic `tac`: `find` gives its hypotheses as in `stepView`, and
`run tac e' h` takes the step to `e'` with them.  The step tactics of HeapLang and of its gas
(`Lantana/Budget/HeapLang/ProofMode.lean`) are two instances. -/
meta def evalStep {H : Type} (find : String → IrisGoal → Expr → Expr → MetaM H)
    (run : String → Expr → H → TacticM Unit) (tac : String) : TacticM Unit := do
  match ← stepView find tac with
  | .step _ e' h => run tac e' h
  | v => throwNoStep tac v

/-- The steps of `evalPures`, at most `bound`; the number of steps taken. -/
meta partial def puresLoop {H : Type} (find : String → IrisGoal → Expr → Expr → MetaM H)
    (run : String → Expr → H → TacticM Unit) (tac : String) (bound : Nat) (taken : Nat := 0) :
    TacticM Nat := do
  if taken ≥ bound then return taken
  let .step φ e' h ← stepView find tac | return taken
  unless ← provesPureCond φ do return taken
  if taken = 0 then run tac e' h
  else
    let saved ← saveState
    try run tac e' h
    catch _ =>
      saved.restore
      return taken
  if let some (_, _, e) ← withMainContext do lwpGoal? (← getMainTarget) then
    if needsEval e then
      try evalTactic (← `(tactic| lwp_expr_eval)) catch _ => pure ()
  puresLoop find run tac bound (taken + 1)

/-- The steps of `evalStep` repeated, with `lwp_expr_eval` between them, until the expression is
a value, has no one-step pure redex, has one whose pure condition `trivial` and `decide` do not
prove, or, after the first step, has one that `run` fails to take; it fails if no step is
taken. -/
meta def evalPures {H : Type} (find : String → IrisGoal → Expr → Expr → MetaM H)
    (run : String → Expr → H → TacticM Unit) (tac : String) : TacticM Unit := do
  if (← puresLoop find run tac 10000) == 0 then throwNoStep tac (← stepView find tac)

/-- The named `lwp_step` with the hypotheses `h`, raising the errors of its elaboration. -/
meta def runStep (tac : String) (_ : Expr) (h : StepHyps) : TacticM Unit := do
  let (H, HG, HF) := (mkIdent h.token, mkIdent h.bill, mkIdent h.fuel)
  let stx ← `(tactic| lwp_step $H $HG $HF)
  try Term.withoutErrToSorry <| evalTactic stx
  catch ex => throwError "{tac}: the step with {H} {HG} {HF} fails (is there fuel left in \
    {HF}?):{indentD ex.toMessageData}"

/-- The token of the goal's thread and expression. -/
meta def findGoalToken (tac : String) : TacticM (TSyntax `ident) := withMainContext do
  let some (ig, i, e) ← lwpGoal? (← getMainTarget)
    | throwError "{tac}: the goal is not an lWP of the proof mode"
  return mkIdent (← findToken tac ig.hyps i e).1

/-- `lwp_step`: `lwp_step H HG HF` with the token `H : threadExpr i C e` of the goal's thread and
expression, the bill `HG : thCarriers i G` and its fuel `HF : Obl.fuels G n` found in the
context.  It fails on a value and on an expression without a one-step pure redex, even after
`lwp_expr_eval`. -/
syntax (name := lwpStepAuto) "lwp_step" : tactic

elab_rules : tactic
  | `(tactic| lwp_step) => evalStep findStepHyps runStep "lwp_step"

/-- `lwp_pure`: `lwp_pure H` with the token `H` of the goal's thread and expression. -/
syntax (name := lwpPureAuto) "lwp_pure" : tactic

elab_rules : tactic
  | `(tactic| lwp_pure) => do
    let H ← findGoalToken "lwp_pure"
    evalTactic (← `(tactic| lwp_pure $H))

/-- `lwp_bind e'`: `lwp_bind e' H` with the token `H` of the goal's thread and expression. -/
syntax (name := lwpBindAuto) "lwp_bind " colGt term:max : tactic

elab_rules : tactic
  | `(tactic| lwp_bind $e') => do
    let H ← findGoalToken "lwp_bind"
    evalTactic (← `(tactic| lwp_bind $e' $H))

/-- `lwp_pures`: `lwp_step` repeated, with `lwp_expr_eval` between steps, until the expression is
a value, has no one-step pure redex, has one whose pure condition `trivial` and `decide` do not
prove, or, after the first step, has one that `lwp_step` fails to take, as when no fuel is left;
it fails if no step is taken.  A call of a `rec` value is a pure redex, a recursive call
included: to stop before a recursive call, leave the bill only the fuel of the steps before
it. -/
syntax (name := lwpPures) "lwp_pures" : tactic

elab_rules : tactic
  | `(tactic| lwp_pures) => evalPures findStepHyps runStep "lwp_pures"

end AutoStep

end Lantana.HeapLang
