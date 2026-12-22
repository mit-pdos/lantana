/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.Handoff

/-! # Tests of the hand-off cell

At a variable signature with the ghost variables of obligations:
* the program of `receive`;
* a sender and a receiver, from `Handoff.send_spec` and `Handoff.receive_spec` by `lwp_apply`;
* the guarantee of the handle, by `GuarOfAt.guar_of`, its code, and the guarantee of a formula
  that holds a hand-off, inferred. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Lib.Handoff
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Lantana.HeapLang.Handoff (isHandoff handoffInvTrSpec vNone)
open Lantana.HeapLang.Task (isTask)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure

/-- The receiver runs the task it finds in the cell. -/
example : Handoff.receive =
    hl_val(rec loop b := match !b with | none() => loop b | some(x) => (fst(x)) (snd(x))) :=
  rfl

/-- A client that sends the task `f a` and returns `1`. -/
def sender (f a : Val) : Val := hl_val(λ b, v(&Handoff.send) b v(&f) v(&a); #1)

/-- A client that receives. -/
def receiver : Val := hl_val(λ b, v(&Handoff.receive) b)

section Variable
variable {S : Sig} [Component (GenMap (GhostVarR OblId)) S.Base]

/-- The sender from `Handoff.send_spec`: its own steps are paid by `4` more units of fuel for each
obligation of the bill. -/
theorem sender_spec : ∃ μ : Measure, ∀ (G : S.Know) (i : ThreadId) (D : OblIds) (b : Loc)
    (f a : Val) (p : Parent) (K K' : OblIds) (γ : GName) (ℓ : Layer),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗
        ([∗set] k ∈ K, Obl.fuel k ℓ 1) ∗ b ↦{.own (Qp.half 1)} vNone ∗ isTask G ℓ f a K ∗
        isHandoff b γ ℓ }}
      hl(v(&(sender f a)) #b) @ G ; i ; ⊤
    l{{ RET hl_val(#1); thCarriers i D ∗ Par.kids p (K' \ K) }} := by
  obtain ⟨μs, hsend⟩ := Handoff.send_spec (S := S)
  refine ⟨4 + μs, fun G i D b f a p K K' γ ℓ => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HP, %hK, HFK, Hb, Htask, #Hh⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold sender
  lwp_pures
  lwp_apply hsend G i D b f a p K K' γ ℓ $$ [$HD $Hfs $HP $HFK $Hb $Htask $Hh] with ⟨HT, HD, HP⟩
  · ipureintro
    exact hK
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HP

/-- The receiver from `Handoff.receive_spec`: its β-step is paid by one more unit of the fuel of
the inbox. -/
theorem receiver_spec : ∃ μ : Measure, ∀ (i : ThreadId) (b : Loc) (g : OblId) (γ : GName)
    (ℓ : Layer),
    l{{ thKids i {g} ∗ thCarriers i {g} ∗ ([∗set] g' ∈ ({g} : OblIds), Obl.fuel g' 0 μ) ∗
        Obl.assigned g 1 ∗ (γ ↪VAR{.own (Qp.half 1)} g) ∗ isHandoff b γ ℓ }}
      hl(v(&receiver) #b) @ i
    l{{ (v : Val), RET v; thKids i ∅ ∗ thCarriers i ∅ }} := by
  obtain ⟨μr, hrecv⟩ := Handoff.receive_spec (S := S)
  refine ⟨1 + μr, fun i b g γ ℓ => ?_⟩
  lwp_start
  iintro ⟨HK, HD, HF, Ag, Gv, #Hh⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfr⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold receiver
  lwp_pures
  lwp_apply hrecv i b g γ ℓ $$ [$HK $HD $Hfr $Ag $Gv $Hh] with %v ⟨HT, HK, HD⟩
  iapply HΦ
  iframe HT HK HD

/-- The guarantee of the handle: always, the cell holds `NONE` or a task. -/
example (b : Loc) (γ : GName) (ℓ : Layer) :
    ⊢ isHandoff (S := S) b γ ℓ ⊨ₜ[1] □ₜ handoffInvTrSpec b :=
  GuarOfAt.guar_of

/-- The handle is persistent and has a code. -/
example (b : Loc) (γ : GName) (ℓ : Layer) :
    Persistent (isHandoff (S := S) b γ ℓ) ∧ Nonempty (HasCode S.level (isHandoff (S := S) b γ ℓ)) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- A formula that holds a hand-off and its cell guarantees the handle's property, inferred. -/
example (b : Loc) (γ : GName) (ℓ : Layer) :
    ⊢ iprop(isHandoff (S := S) b γ ℓ ∗ b ↦{.own (Qp.half 1)} vNone) ⊨ₜ[1]
      □ₜ handoffInvTrSpec b ∧ₜ pointsToTr b vNone (.own (Qp.half 1)) :=
  IntoGuarAt.into_guar

end Variable

/-- The handle's property gives the cell's: always `NONE` or a task. -/
example (b : Loc) : (□ₜ handoffInvTrSpec b) ⊆ Handoff.handoffTr b :=
  Handoff.handoffInvTrSpec_handoffTr b

end LantanaTest.HeapLang.Lib.Handoff

end
