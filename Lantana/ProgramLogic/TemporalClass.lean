/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.TemporalRegistry
public import Lantana.BaseLogic.Obligations.MUpd

/-! # The ghost state of the temporal layer

`TemporalGS_gen` bundles the ghost state of the obligation model, of the history and of the temporal
registry; `TemporalInterp_gen` is the interpretation of the temporal layer, a parameter the program
logic threads without knowing its content (the trace layer fixes it to the registry state), and
`TemporalInterpDec` an interpretation at every decoder.

The ghost state of the model, `ModelGS_gen`, is in `Lantana.BaseLogic.Model.MUpd`; the ghost state
of the registry, `RegGS_gen`, is in `Lantana.ProgramLogic.TemporalRegistry`.
See `docs/adequacy.md`, §1.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

universe u

/-- The language-dependent ghost state of the temporal layer: the history and the registry, whose
entries are indexed by the levels `Lv`. The language and the levels are output parameters: the
ghost signature `G` carries one language, so that formulas such as `alwaysI N P` need no
language annotations. The ghost state of the obligation model (`ModelGS_gen Idx G`) is independent
of the language and stays a separate instance argument. -/
class TemporalGS_gen (Expr State Event : outParam Type) (Lv : outParam (Type u)) (G : GSig)
    extends toHistGS : HistGS_gen Expr State Event G, toRegGS : RegGS_gen Expr State Event Lv G

/-- The ghost names of the temporal layer: of the history, of the registry list and of its base. -/
structure TemporalNames where
  /-- The ghost name of the history. -/
  hist : GName
  /-- The ghost name of the registry list. -/
  reg : GName
  /-- The ghost name of the base of the registry. -/
  regBase : GName

/-- The ghost state of the temporal layer at the names `γ`, over the cameras `G`. -/
@[reducible] def TemporalGS_gen.ofNames {Expr State Event : Type} {Lv : Type u} {G : GSig}
    [RegGpreS_gen Expr State Event Lv G] [MonoListG_gen G (HistEntry Expr State Event)]
    (γ : TemporalNames) : TemporalGS_gen Expr State Event Lv G where
  toHistGS := HistGS_gen.ofName γ.hist
  toRegGS := RegGS_gen.ofName γ.reg γ.regBase

/-- The interpretation of the temporal layer; one interpretation per instance of the ghost
state. The language is an output parameter: the propositions `PROP` carry one language (so that
the model update `|={E}=>m P`, whose `P` does not mention the language, elaborates). -/
class TemporalInterp_gen (Expr State Event : outParam Type) (PROP : Type _) {G : outParam GSig}
    {Lv : outParam (Type u)} {Idx : Type} [GhostG PROP G] [ModelGS_gen Idx G]
    [TemporalGS_gen Expr State Event Lv G] [StateInterp_gen Expr State Event PROP] where
  /-- The interpretation. -/
  interp : PROP

/-- An interpretation of the temporal layer at every decoder `DecGS PROP K`; at the decoder in
scope it is the interpretation (`TemporalInterpDec.toTemporalInterp`). A development whose
decoder depends on a knowledge takes the interpretation at the decoder of each knowledge. -/
class TemporalInterpDec (Expr State Event : outParam Type) (PROP : Type _)
    (K : outParam (Type _)) {G : outParam GSig} {Lv : outParam (Type u)} {Idx : Type}
    [GhostG PROP G] [ModelGS_gen Idx G] [TemporalGS_gen Expr State Event Lv G]
    [StateInterp_gen Expr State Event PROP] where
  /-- The interpretation at a decoder. -/
  interpAt : DecGS PROP K → TemporalInterp_gen Expr State Event PROP

/-- The interpretation at the decoder in scope. -/
instance (priority := low) TemporalInterpDec.toTemporalInterp {Expr State Event : Type}
    {PROP : Type _} {K : Type _} {G : GSig} {Lv : Type u} [GhostG PROP G] {Idx : Type}
    [ModelGS_gen Idx G] [TemporalGS_gen Expr State Event Lv G]
    [StateInterp_gen Expr State Event PROP]
    [T : TemporalInterpDec Expr State Event PROP K] [D : DecGS PROP K] :
    TemporalInterp_gen Expr State Event PROP :=
  T.interpAt D

/-- The interpretation of the temporal layer, with the language explicit. -/
abbrev temporalInterp (Expr State Event : Type) {PROP : Type _} {G : GSig} {Lv : Type u}
    [GhostG PROP G] {Idx : Type} [ModelGS_gen Idx G] [TemporalGS_gen Expr State Event Lv G]
    [StateInterp_gen Expr State Event PROP] [TemporalInterp_gen Expr State Event PROP] : PROP :=
  TemporalInterp_gen.interp (Expr := Expr) (State := State) (Event := Event) (Idx := Idx)

/-- What the program logic threads between steps and through model updates: the history
interpretation and the interpretation of the temporal layer. -/
def historyTInterp {Expr State Event : Type} {PROP : Type _} {G : GSig} {Lv : Type u}
    [GhostG PROP G] {Idx : Type} [ModelGS_gen Idx G] [TemporalGS_gen Expr State Event Lv G]
    [StateInterp_gen Expr State Event PROP] [TemporalInterp_gen Expr State Event PROP]
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    PROP :=
  iprop(historyInterp h n σ tp ∗ temporalInterp Expr State Event)

section
variable {Expr State Event : Type} {PROP : Type _} {G : GSig} {Lv : Type u} [GhostG PROP G]
  {Idx : Type} [ModelGS_gen Idx G] [TemporalGS_gen Expr State Event Lv G]
  [StateInterp_gen Expr State Event PROP] [TemporalInterp_gen Expr State Event PROP]
  (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)

open Iris.BI Iris.ProofMode

/-- The state interpretation out of `historyTInterp`, at the events of the history, and back. -/
theorem historyTInterp_acc :
    historyTInterp (PROP := PROP) h n σ tp ⊢ stateInterp σ (histEvents h) tp ∗
      (stateInterp σ (histEvents h) tp -∗ historyTInterp h n σ tp) := by
  unfold historyTInterp historyInterp
  iintro ⟨⟨%hh, Ha, Hs⟩, HT⟩
  iframe Hs
  iintro Hs
  iframe Ha Hs HT
  ipureintro
  exact hh

/-- The state interpretation out of `historyTInterp`, at the events of the history; given back
after a step to `σ₂` and `tp₂` that emits `es`, the history has the step's entry appended. -/
theorem historyTInterp_step :
    historyTInterp (PROP := PROP) h n σ tp ⊢ stateInterp σ (histEvents h) tp ∗
      ∀ (σ₂ : State) (tp₂ : ThreadPool Expr) (es : List Event),
        stateInterp σ₂ (histEvents h ++ es) tp₂ ==∗
          historyTInterp (h ++ [(σ₂, tp₂, es)]) (n + 1) σ₂ tp₂ := by
  unfold historyTInterp historyInterp
  iintro ⟨⟨%hh, Ha, Hs⟩, HT⟩
  have hne : h ≠ [] := fun he => by simp [he] at hh
  iframe Hs
  iintro %σ₂ %tp₂ %es Hs
  imod histAuth_append h [(σ₂, tp₂, es)] $$ Ha with Ha
  rw [histEvents_append_singleton hne]
  iframe Ha Hs HT
  ipureintro
  simp [hh.1]

end

end Lantana
