/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.ProgramLogic.Cut
public import Lantana.Trace.Guarantee

/-! # The temporal laws of HeapLang

The heap assertions are state facts (`StateFact`), so that they are the atoms of trace
properties: `l ↦{dq} v` says `PointsToSat l dq v`, `threadExpr i C e` says
`ThreadExprSat i C e`, and a freed location `l ↦{dq} none` says `FreedSat l`; the state
interpretation and the postcondition of forked threads have rank zero (`StateInterpRank`,
`ForkPostRank`). See `docs/adequacy.md`, §2.1.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana

instance instStateInterpRank {GF : WorldSig} [HeapStateGS GF] :
    StateInterpRank Exp State Empty GF :=
  ⟨fun σ _ tp => stateInterp_hasRank σ tp⟩

instance instForkPostRank {GF : WorldSig} [HeapGS GF] : ForkPostRank Exp State Empty Val GF :=
  ⟨fun _ _ => ⟨NoStepIndex.fits_true _⟩⟩

variable {GF : WorldSig} {Idx : Type} [ModelGS Idx GF] [HeapGS GF]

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

instance pointsTo_stateFact (l : Loc) (dq : DFrac) (v : Val) :
    StateFact (l ↦{dq} some v : IProp GF) (PointsToSat l dq v) where
  state_fact σ _ tp := pointsTo_stateInterp σ tp l dq v

instance threadExpr_stateFact (i : ThreadId) (C : List ECtxItem) (e : Exp) :
    StateFact (threadExpr (GF := GF) i C e) (ThreadExprSat i C e) where
  state_fact σ _ tp := threadExpr_stateInterp σ tp i C e

instance freed_stateFact (l : Loc) (dq : DFrac) :
    StateFact (l ↦{dq} (none : Option Val) : IProp GF) (FreedSat l) where
  state_fact σ _ tp := freed_stateInterp σ tp l dq

/-! ## Trace-level facts about the heap atoms -/

open scoped Lantana.TrProp

/-- A freed location as a trace property. -/
abbrev freedTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  TrProp.state (FreedSat l)

/-- A location holds one value at a time. -/
theorem pointsToTr_agree (l : Loc) (dq₁ dq₂ : DFrac) (v₁ v₂ : Val) :
    (TrProp.state (PointsToSat l dq₁ v₁) ∧ₜ TrProp.state (PointsToSat l dq₂ v₂) :
      TrProp (EventCfg Exp State Empty)) ⊆ ⌜v₁ = v₂⌝ₜ := by
  intro τ ⟨h₁, h₂⟩
  simp only [TrProp.state, TrProp.stateEvents, PointsToSat] at h₁ h₂
  exact (by simpa using h₁.symm.trans h₂ : v₁ = v₂)

/-- A location is not both allocated and freed. -/
theorem state_pointsToSat_freedSat {l : Loc} {dq : DFrac} {v : Val}
    {τ : Trace (EventCfg Exp State Empty)}
    (h₁ : TrProp.state (PointsToSat l dq v) τ) (h₂ : TrProp.state (FreedSat l) τ) : False := by
  simp only [TrProp.state, TrProp.stateEvents, PointsToSat, FreedSat] at h₁ h₂
  exact absurd (h₁.symm.trans h₂) (by simp)

end Lantana.HeapLang
