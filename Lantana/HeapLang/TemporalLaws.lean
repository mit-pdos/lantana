/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.Trace.Guarantee

/-! # The temporal laws of HeapLang

Rocq `lantana_heap_lang/temporal_laws.v`: the heap assertions are state facts (`StateFact`),
so that they are the atoms of trace specifications: `l ↦{dq} v` says `PointsToSat l dq v`,
`threadExpr i C e` says `ThreadExprSat i C e`, and a freed location `l ↦{dq} none` says
`FreedSat l`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana

variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]

omit [ModelGS Idx GF] in
theorem freed_stateInterp (σ : State) (tp : ThreadPool Exp) (l : Loc) (dq : DFrac) :
    stateInterp (GF := GF) σ tp ∗ l ↦{dq} (none : Option Val) ⊢ ⌜FreedSat l σ tp⌝ := by
  unfold stateInterp
  iintro ⟨⟨Hh, -⟩, Hl⟩
  ihave %h : ⌜σ.get? l = some none⌝ $$ [Hh Hl]
  · iapply genHeapInterp_lookup
    iframe
  ipureintro
  exact h

@[lantana_alias pointsto_state_fact]
instance pointsTo_stateFact (l : Loc) (dq : DFrac) (v : Val) :
    StateFact (l ↦{dq} some v : IProp GF) (PointsToSat l dq v) where
  state_fact σ tp := pointsTo_stateInterp σ tp l dq v

@[lantana_alias thread_expr_state_fact]
instance threadExpr_stateFact (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    StateFact (threadExpr (GF := GF) i C e) (ThreadExprSat i C e) where
  state_fact σ tp := threadExpr_stateInterp σ tp i C e

@[lantana_alias freed_state_fact]
instance freed_stateFact (l : Loc) (dq : DFrac) :
    StateFact (l ↦{dq} (none : Option Val) : IProp GF) (FreedSat l) where
  state_fact σ tp := freed_stateInterp σ tp l dq

/-! ## Trace-level facts about the heap atoms -/

open scoped Lantana.TrProp

/-- A freed location as a trace specification (Rocq `freed_trSpec`). -/
@[lantana_alias freed_trSpec]
abbrev freedTrSpec {GF : BundledGFunctors} (l : Loc) : TrSpec Exp State GF :=
  TrSpec.state (FreedSat l)

/-- A location holds one value at a time (Rocq `tr_pointsto_agree`). -/
@[lantana_alias tr_pointsto_agree]
theorem pointsToTr_agree (l : Loc) (dq₁ dq₂ : DFrac) (v₁ v₂ : Val) :
    (TrProp.state (PointsToSat l dq₁ v₁) ∧ₜ TrProp.state (PointsToSat l dq₂ v₂) :
      TrProp (Cfg Exp State)) ⊆ ⌜v₁ = v₂⌝ₜ := by
  intro τ ⟨h₁, h₂⟩
  simp only [TrProp.state, PointsToSat] at h₁ h₂
  exact (by simpa using h₁.symm.trans h₂ : v₁ = v₂)

/-- A location is not both allocated and freed (Rocq `tr_pointsto_freed`). -/
@[lantana_alias tr_pointsto_freed]
theorem state_pointsToSat_freedSat {l : Loc} {dq : DFrac} {v : Val} {τ : Trace (Cfg Exp State)}
    (h₁ : TrProp.state (PointsToSat l dq v) τ) (h₂ : TrProp.state (FreedSat l) τ) : False := by
  simp only [TrProp.state, PointsToSat, FreedSat] at h₁ h₂
  exact absurd (h₁.symm.trans h₂) (by simp)

end Lantana.HeapLang
