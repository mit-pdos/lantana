/- Waits for the crash registry: `eraReadings` is a `CrashRegistry.Readings Expr State Event
Promise` and `toySpec` reads `(eraReadings g).spec`, the structure `Readings` and its reading
`Readings.spec` of `old/Lantana/Trace/CrashRegistry/Basic.lean` (pure definitions, not yet in
`Lantana/Extensions/CrashRegistry/`). Its imports name `Lantana.ToyMach.Resources`, ported, for
`Promise`; nothing else of this file uses the ghost state. -/
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources

/-! # ToyMach: the readings of the system's formulas

What the formulas of the verified system say on traces: the readings of an era's group of the
crash registry (`eraReadings`, with `FlagStored` and `DevPopped`), of an era's formula on the
reservation (`resvSpec`) and of the global formula (`toySpec`).  They have no ghost state; the
formulas are in `Lantana.ToyMach.System.EraRegistry` and `Lantana.ToyMach.System.Invariants`.
See `docs/toymach.md`, §4.1 and §7. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris.Std
open scoped Lantana.TrProp

/-- Era `g` is live and its stores begin with the reset value and the flag. -/
def FlagStored (g : Nat) (σ : State) : Prop := σ.Live g ∧ [0, 1] <+: σ.m.stores

/-- Era `g` is live, and it has emitted more than `m` bytes or its queue is empty. -/
def DevPopped (g m : Nat) (σ : State) (es : List Event) : Prop :=
  σ.Live g ∧ (m < (openBytes es).length ∨ σ.m.queue = [])

/-- The readings of era `g`'s group: the left sides `True`; the goals, the flag stored, the
secondary halted and one more pop of the device, each or the era over; the link, the secondary
halted or its promise registered, and, while the era is live, a promise `devPops` of the bytes
emitted registered; the dead state, the era over. -/
def eraReadings (g : Nat) : CrashRegistry.Readings Expr State Event Promise where
  left _ := ⌜True⌝ₜ
  goal t := match t with
    | .flagStored => TrProp.state fun σ _ => FlagStored g σ ∨ g < σ.gen
    | .secHalts => TrProp.state fun σ tp => SecHalted g tp ∨ g < σ.gen
    | .devPops m => TrProp.stateEvents fun σ es _ => DevPopped g m σ es ∨ g < σ.gen
  linkSpec tags := TrProp.stateEvents fun σ es tp =>
    (SecHalted g tp ∨ ∃ k, get? tags k = some Promise.secHalts) ∧
      (σ.Live g → ∃ k, get? tags k = some (Promise.devPops (openBytes es).length))
  deadSpec := TrProp.state fun σ _ => g < σ.gen

/-- The reading of an era's formula on the reservation: while era `g` is live, the primary does
not hold the reservation. -/
def resvSpec (g : Nat) : TrProp (EventCfg Expr State Event) :=
  TrProp.state fun σ _ => σ.Live g → σ.m.resv ≠ some .primary

/-- The reading of the global formula: the events so far are well formed, and the power is off
or, at the current generation `g`, the reservation's fact of era `g` and the reading of era
`g`'s group hold from here on. -/
def toySpec : TrProp (EventCfg Expr State Event) :=
  TrProp.stateEvents (fun _ es _ => EventsWellFormed es) ∧ₜ
    (powerOff ∨ₜ
      ∃ₜ g : Nat, TrProp.state (fun σ _ => σ.gen = g) ∧ₜ □ₜ resvSpec g ∧ₜ
        □ₜ (eraReadings g).spec)

end Lantana.ToyMach
