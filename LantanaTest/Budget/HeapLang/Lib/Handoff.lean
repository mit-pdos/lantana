/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Lib.Handoff

/-! # Tests of the hand-off cell paid by units

At a variable signature with the ghost variables of obligations, a sender and a receiver, each
with a depth of its own above that of the function it calls, whose call is paid by `gas_unit` and
applied by `lwp_apply` from `Handoff.Budgeted.send_spec` and `Handoff.Budgeted.receive_spec`. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Lib.Handoff
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Handoff (isHandoff vNone)
open Lantana.HeapLang.Task (isTask)
open scoped Lantana.HeapLang.Sig

/-- A client that sends the task `f a` and returns `1`. -/
def sender (f a : Val) : Val := hl_val(λ b, v(&Handoff.send) b v(&f) v(&a); #1)

/-- The depth of `sender`, above that of `send`. -/
abbrev senderDepth : Depth := Depth.above [Handoff.Budgeted.sendDepth]

/-- A client that receives. -/
def receiver : Val := hl_val(λ b, v(&Handoff.receive) b)

/-- The depth of `receiver`, above that of `receive`. -/
abbrev receiverDepth : Depth := Depth.above [Handoff.Budgeted.receiveDepth]

section Variable
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The sender from `Handoff.Budgeted.send_spec`, paid by a unit of its depth. -/
theorem sender_spec (L : Layer) (G : S.Know) (i : ThreadId) (D : OblIds) (b : Loc) (f a : Val)
    (p : Parent) (K K' : OblIds) (γ : GName) (ℓ : Layer) :
    l{{ thCarriers i D ∗ Budget.unit D L senderDepth ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗
        Budget.seed K ℓ ∗ b ↦{.own (Qp.half 1)} vNone ∗ isTask G ℓ f a K ∗ isHandoff b γ ℓ }}
      hl(v(&(sender f a)) #b) @ G ; i ; ⊤
    l{{ RET hl_val(#1); thCarriers i D ∗ Par.kids p (K' \ K) }} := by
  lwp_start
  iintro ⟨HD, HB, HP, %hK, HFK, Hb, Htask, #Hh⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold sender
  gas_pures
  gas_unit HB : Handoff.Budgeted.sendDepth
  lwp_apply Handoff.Budgeted.send_spec L G i D b f a p K K' γ ℓ $$
    [$HD $HB $HP $HFK $Hb $Htask $Hh] with ⟨HT, HD, HP⟩
  · ipureintro
    exact hK
  gas_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HP

/-- The receiver from `Handoff.Budgeted.receive_spec`, paid by a unit of its depth for its
inbox. -/
theorem receiver_spec (L : Layer) (i : ThreadId) (b : Loc) (g : OblId) (γ : GName)
    (ℓ : Layer) :
    l{{ thKids i {g} ∗ thCarriers i {g} ∗ Budget.unit {g} L receiverDepth ∗ Obl.assigned g 1 ∗
        (γ ↪VAR{.own (Qp.half 1)} g) ∗ isHandoff b γ ℓ }}
      hl(v(&receiver) #b) @ i
    l{{ (v : Val), RET v; thKids i ∅ ∗ thCarriers i ∅ }} := by
  lwp_start
  iintro ⟨HK, HD, HB, Ag, Gv, #Hh⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold receiver
  gas_pures
  gas_unit HB : Handoff.Budgeted.receiveDepth
  lwp_apply Handoff.Budgeted.receive_spec L i b g γ ℓ $$ [$HK $HD $HB $Ag $Gv $Hh] with
    %v ⟨HT, HK, HD⟩
  iapply HΦ
  iframe HT HK HD

end Variable

end LantanaTest.Budget.HeapLang.Lib.Handoff

end
