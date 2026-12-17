/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.Trace.Guarantee

/-! # The temporal laws of HeapLang

The heap assertions are state facts (`StateFact`), so that they are the atoms of trace
properties: `l ↦{dq} v` says `PointsToSat l dq v`, `threadExpr i C e` says
`ThreadExprSat i C e`, and a freed location `l ↦{dq} none` says `FreedSat l`. See
`docs/adequacy.md`, §2.1.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  {Idx : Type} [ModelGS_gen Idx GS] [HeapGS_gen Lv GS]

omit [ModelGS_gen Idx GS] in
theorem freed_stateInterp (σ : State) (tp : ThreadPool Exp) (l : Loc) (dq : DFrac) :
    stateInterp (PROP := PROP) σ tp ∗ l ↦{dq} (none : Option Val) ⊢ ⌜FreedSat l σ tp⌝ := by
  unfold stateInterp
  iintro ⟨⟨Hh, -⟩, Hl⟩
  ihave %h : ⌜σ.get? l = some none⌝ $$ [Hh Hl]
  · iapply genHeapInterp_lookup
    iframe
  ipureintro
  exact h

instance pointsTo_stateFact (l : Loc) (dq : DFrac) (v : Val) :
    StateFact (l ↦{dq} some v : PROP) (PointsToSat l dq v) where
  state_fact σ _ tp := pointsTo_stateInterp σ tp l dq v

instance threadExpr_stateFact (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    StateFact (threadExpr (PROP := PROP) i C e) (ThreadExprSat i C e) where
  state_fact σ _ tp := threadExpr_stateInterp σ tp i C e

instance freed_stateFact (l : Loc) (dq : DFrac) :
    StateFact (l ↦{dq} (none : Option Val) : PROP) (FreedSat l) where
  state_fact σ _ tp := freed_stateInterp σ tp l dq

/-! ## Trace-level facts about the heap atoms -/

open scoped Lantana.TrProp

/-- `l ↦{dq} v` as a trace property: `l` holds `v` in the current state. The fraction is not
visible on traces; it is an argument so that the property is the one inferred from `l ↦{dq} v`. -/
abbrev pointsToTr (l : Loc) (v : Val) (dq : DFrac := .own 1) :
    TrProp (EventCfg Exp State Empty) :=
  TrProp.state (PointsToSat l dq v)

/-- A freed location as a trace property. -/
abbrev freedTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  TrProp.state (FreedSat l)

theorem pointsToTr_agree {l : Loc} {v₁ v₂ : Val} {dq₁ dq₂ : DFrac}
    {τ : Trace (EventCfg Exp State Empty)} (h₁ : pointsToTr l v₁ dq₁ τ)
    (h₂ : pointsToTr l v₂ dq₂ τ) : v₁ = v₂ := by
  simp only [TrProp.state, TrProp.stateEvents, PointsToSat] at h₁ h₂
  simpa using h₁.symm.trans h₂

theorem not_freedTrSpec_of_pointsToTr {l : Loc} {v : Val} {dq : DFrac}
    {τ : Trace (EventCfg Exp State Empty)} (h : pointsToTr l v dq τ) : ¬ freedTrSpec l τ := by
  intro h₂
  simp only [TrProp.state, TrProp.stateEvents, PointsToSat, FreedSat] at h h₂
  exact absurd (h.symm.trans h₂) (by simp)

end Lantana.HeapLang
