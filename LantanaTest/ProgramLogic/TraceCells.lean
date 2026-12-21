/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Semantics
public import Lantana.ProgramLogic.Registry
public import LantanaTest.Model.World

/-! # The base of the tests of the trace layer

The base of the tests of the model (`LantanaTest/Model/World.lean`) extended with the cells of
the trace layer of HeapLang, as a development states it: a definition with its own algebra and
its own memberships. The cells of the trace layer are three distinct components; the initial
element gives the history interpretation at the first configuration, the empty registry state and
the whole base of the registry. The tests of the history and of the registry use `Base`. See
`Lantana/ProgramLogic/TraceCells.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.TraceCells
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex Lantana Lantana.Model Lantana.HeapLang

/-- The base of the tests: the heap, the cells of the model and those of the trace layer of
HeapLang. -/
def Base : Type 2 := LantanaTest.Model.World.Base × TraceR Exp State Empty

/-- Found in one step. -/
instance Base.instUCMRA : UCMRA Base := by unfold Base; infer_instance

/-- The cells of the model in the base. -/
instance Base.modelIn : ModelIn Nat Base := by unfold Base; infer_instance

/-- The heap in the base. -/
instance Base.heapIn : HeapIn Nat Nat NatMap Base := by unfold Base; infer_instance

/-- The cells of the trace layer in the base. -/
instance Base.traceIn : TraceIn Exp State Empty Base := by unfold Base; infer_instance

/-- The entries of the registry of HeapLang. -/
abbrev Entry := RegEntry (EventCfg Exp State Empty)

/-! ## Three cells -/

/-- The history is the first cell. -/
example (a : MonoList (DiscreteO (HistEntry Exp State Empty))) :
    (TraceR.history.inj a : TraceR Exp State Empty) = (a, unit, unit) :=
  rfl

/-- The registry is the second cell. -/
example (a : MonoList (DiscreteO (Nat × Entry))) :
    (TraceR.registry.inj a : TraceR Exp State Empty) = (unit, a, unit) :=
  rfl

/-- The base of the registry is the third cell, apart from the registry. -/
example (a : MonoList (DiscreteO (Nat × Entry))) :
    (TraceR.registryBase.inj a : TraceR Exp State Empty) = (unit, unit, a) :=
  rfl

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The propositions of the history and the registry have the least rank, found by instance
search, and name no language: the base gives it. -/
example (h : List (HistEntry Exp State Empty)) (n : Nat) (st : HistEntry Exp State Empty)
    (l : List (Nat × Entry)) (j p : Nat) (e : Entry) (q : Qp) (m : Nat) :
    HasRank (iprop(histAuth h ∗ histEvent n st ∗ histLb h ∗ regAuth l ∗ regLb l ∗
      regIdx j p e ∗ regBase q m) : iProp Base GF) Rank.zero :=
  inferInstance

/-! ## The initial resources -/

variable [LProgramG Base GF Exp State Empty Val]

/-- The initial resources of the trace layer: one element of the base, valid, whose ownership
gives, with the state interpretation before any event, the history interpretation at the first
configuration, the empty registry state for any interpretation of the entries and the whole base
of the registry. -/
example (σ : State) (tp : ThreadPool Exp) (Hd : Nat → Entry → iProp Base GF) :
    ∃ b : Base, ✓ b ∧ ((ownBase b ∗ stateInterp σ [] tp : iProp Base GF) ⊢
      historyInterp [(σ, tp, [])] 0 σ tp ∗ regStateWith Hd ∗ regBase 1 0) := by
  obtain ⟨b, hb, hinit⟩ := exists_trace_init (B := Base) (GF := GF) (σ, tp, [])
  refine ⟨b, hb, (sep_mono_left hinit).trans ?_⟩
  iintro ⟨⟨Hh, Hr, Hb⟩, Hs⟩
  isplitl [Hh Hs]
  · iapply historyInterp_init
    unfold histAuth
    iframe Hh Hs
  isplitl [Hr]
  · iapply regStateWith_init
    iapply regAuth_init $$ Hr
  · iapply regBase_init $$ Hb

end LantanaTest.ProgramLogic.TraceCells
