-- Cut down: lines 1–447 (fair runs, systems, certificates, bundles, records and guarantees) are
-- `Lantana/ProgramLogic/Record.lean`; what is left is the canonical property and the classes of
-- state facts, for the lane of the rules of guarantees (`GuaranteeRules`).
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.StateAtom
public import Lantana.Trace.Adequacy.Step
public import Lantana.ProgramLogic.Fairness
public import Lantana.ProgramLogic.OblForestRules

/-! # Temporal guarantees `P ⊨ₜ[s] G`: records, bundles and the one-step property

The guarantee `P ⊨ₜ[s] G` (`guarAt`) at the level `s` of a level order `Lv`: whenever `P` holds,
the rest of the execution satisfies the trace property `G`, recorded at `s`. A record of a fact is
defined by well-founded recursion on the level: it gives the fact against any running system with
the one-step property at its level that gives the records below it. The file also holds the
certificates and bundles of the checks, the canonical property and the classes of state facts.
See `docs/adequacy.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.Std LawfulPartialMap
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {Lv : Type _} [Level Lv] {PROP : Type _} {GS : GSig}
  {Nm K : Type _} [LogicG PROP GS Nm K]

/-! ## The canonical trace property -/

section Canon
variable {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS] [TemporalGS_gen Expr State Event Lv GS]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [StateInterp_gen Expr State Event PROP]
  [Fairness.Assumptions Idx Expr State]

/-- The canonical trace property guaranteed by `Q` at `s`: the meet of all trace properties
validly guaranteed by `Q` at `s`. -/
def TrProp.canonAt (s : Lv) (Q : PROP) : TrProp (EventCfg Expr State Event) :=
  fun τ => ∀ G : {G : TrProp (EventCfg Expr State Event) // ⊢ Q ⊨ₜ[s] G}, G.1 τ

end Canon

/-! ## State facts -/

/-- `StateFact P φ`: the state interpretation, after any events, and `P` determine the state
predicate `φ` (the rule is `guarAt_stateFact`). -/
class StateFact [StateInterp_gen Expr State Event PROP] (P : PROP)
    (φ : outParam (State → ThreadPool Expr → Prop)) : Prop where
  state_fact : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ⌜φ σ tp⌝

/-- `StateEventsFact P φ`: the state interpretation and `P` determine the predicate `φ` of the
state, the events so far and the thread pool (the rule is `guarAt_stateEventsFact`). -/
class StateEventsFact [StateInterp_gen Expr State Event PROP] (P : PROP)
    (φ : outParam (State → List Event → ThreadPool Expr → Prop)) : Prop where
  stateEvents_fact : ∀ (σ : State) (es : List Event) (tp : ThreadPool Expr),
    stateInterp σ es tp ∗ P ⊢ ⌜φ σ es tp⌝

end Lantana
