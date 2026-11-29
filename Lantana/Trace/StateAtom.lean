/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Configuration

/-! # The state atoms

The atoms of Lantana's trace properties: a predicate on the current state, the events so far and
the thread pool (`TrProp.stateEvents`), its case that ignores the events (`TrProp.state`), and
their rules; the connectives and the LTL rules are generic (`Lantana.Temporal`).

Trace properties (`TrProp`), their connectives and notations are generic, over any
configuration type (`Lantana.Temporal.Trace`), and so are the rules of `R ⊆ S` for the
connectives, LTL and the fixpoints (`Lantana.Temporal.TracePropRules`). Lantana's traces are
runs, `Trace (EventCfg Expr State Event)`, and this module adds the language's atoms and their
rules.
-/

@[expose] public section

namespace Lantana.TrProp

variable {Expr State Event : Type}

open scoped Lantana.TrProp

/-- A predicate on the current state, the events so far and the current thread pool. -/
def stateEvents (φ : State → List Event → ThreadPool Expr → Prop) :
    TrProp (EventCfg Expr State Event) :=
  fun τ => φ τ.now.cfg.2 τ.events τ.now.cfg.1

/-- A predicate on the current state and thread pool: the state atoms, the case of
`stateEvents` that ignores the events. -/
def state (φ : State → ThreadPool Expr → Prop) : TrProp (EventCfg Expr State Event) :=
  stateEvents fun σ _ tp => φ σ tp

/-! ## Rules -/

theorem stateEvents_mono {φ ψ : State → List Event → ThreadPool Expr → Prop}
    (h : ∀ σ es tp, φ σ es tp → ψ σ es tp) : stateEvents φ ⊆ stateEvents ψ :=
  fun _ hφ => h _ _ _ hφ

theorem state_mono {φ ψ : State → ThreadPool Expr → Prop} (h : ∀ σ tp, φ σ tp → ψ σ tp) :
    (state φ : TrProp (EventCfg Expr State Event)) ⊆ state ψ := fun _ hφ => h _ _ hφ

theorem state_and {φ ψ : State → ThreadPool Expr → Prop} :
    (state φ ∧ₜ state ψ : TrProp (EventCfg Expr State Event)) ⊆
      state fun σ tp => φ σ tp ∧ ψ σ tp := fun _ h => h

theorem and_state {φ ψ : State → ThreadPool Expr → Prop} :
    (state (fun σ tp => φ σ tp ∧ ψ σ tp) : TrProp (EventCfg Expr State Event)) ⊆
      (state φ ∧ₜ state ψ) := fun _ h => h

theorem state_pure {φ : State → ThreadPool Expr → Prop} {ψ : Prop} (h : ∀ σ tp, φ σ tp → ψ) :
    (state φ : TrProp (EventCfg Expr State Event)) ⊆ ⌜ψ⌝ₜ := fun _ hφ => h _ _ hφ

theorem pure_state {φ : Prop} {ψ : State → ThreadPool Expr → Prop} (h : φ → ∀ σ tp, ψ σ tp) :
    (⌜φ⌝ₜ : TrProp (EventCfg Expr State Event)) ⊆ state ψ := fun _ hφ => h hφ _ _

end Lantana.TrProp
