/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.State
public import Lantana.ProgramLogic.GuaranteeRules

/-! # The temporal laws of HeapLang

The heap assertions are state facts (`StateFact`), so that they are the atoms of trace
properties: `l ↦{dq} v` says `PointsToSat l dq v`, `threadExpr i C e` says
`ThreadExprSat i C e`, and a freed location, `pointsTo l dq none`, says `FreedSat l`. See
`docs/adequacy.md`, §2.1.

## Main statements
`pointsTo_stateFact`, `threadExpr_stateFact`, `freed_stateFact`, `pointsToTr_agree`,
`not_freedTrSpec_of_pointsToTr` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana.HeapLangNotation

section Facts

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B]

/-- A freed location holds in the state. -/
theorem freed_stateInterp (σ : State) (es : List Empty) (tp : ThreadPool Exp) (l : Loc)
    (dq : DFrac) :
    stateInterp σ es tp ∗ pointsTo l dq (none : Option Val) ⊢
      (⌜FreedSat l σ tp⌝ : iProp B GF) := by
  rw [stateInterp_eq]
  iintro ⟨⟨Hh, -⟩, Hl⟩
  ihave %h := pointsTo_lookup $$ [$Hh $Hl]
  ipureintro
  exact h

/-- A points-to is a state fact. -/
instance pointsTo_stateFact (l : Loc) (dq : DFrac) (v : Val) :
    StateFact (l ↦{dq} v : iProp B GF) (PointsToSat l dq v) where
  state_fact σ es tp := pointsTo_stateInterp σ es tp l dq v

/-- The token of a thread is a state fact. -/
instance threadExpr_stateFact (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    StateFact (threadExpr i C e : iProp B GF) (ThreadExprSat i C e) where
  state_fact σ es tp := threadExpr_stateInterp σ es tp i C e

/-- A freed location is a state fact. -/
instance freed_stateFact (l : Loc) (dq : DFrac) :
    StateFact (pointsTo l dq (none : Option Val) : iProp B GF) (FreedSat l) where
  state_fact σ es tp := freed_stateInterp σ es tp l dq

end Facts

/-! ## The heap atoms on traces -/

open scoped Lantana.TrProp

/-- `l ↦{dq} v` as a trace property: `l` holds `v` in the current state. The fraction is not
visible on traces; it is an argument so that the property is the one inferred from `l ↦{dq} v`. -/
abbrev pointsToTr (l : Loc) (v : Val) (dq : DFrac := .own 1) :
    TrProp (EventCfg Exp State Empty) :=
  TrProp.state (PointsToSat l dq v)

/-- A freed location as a trace property. -/
abbrev freedTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  TrProp.state (FreedSat l)

/-- Two points-to of a location on a trace hold the same value. -/
theorem pointsToTr_agree {l : Loc} {v₁ v₂ : Val} {dq₁ dq₂ : DFrac}
    {τ : Trace (EventCfg Exp State Empty)} (h₁ : pointsToTr l v₁ dq₁ τ)
    (h₂ : pointsToTr l v₂ dq₂ τ) : v₁ = v₂ := by
  simp only [TrProp.state, TrProp.stateEvents, PointsToSat] at h₁ h₂
  simpa using h₁.symm.trans h₂

/-- A location with a points-to on a trace is not freed there. -/
theorem not_freedTrSpec_of_pointsToTr {l : Loc} {v : Val} {dq : DFrac}
    {τ : Trace (EventCfg Exp State Empty)} (h : pointsToTr l v dq τ) : ¬ freedTrSpec l τ := by
  intro h₂
  simp only [TrProp.state, TrProp.stateEvents, PointsToSat, FreedSat] at h h₂
  exact absurd (h.symm.trans h₂) (by simp)

end Lantana.HeapLang
