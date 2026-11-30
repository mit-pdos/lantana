/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Spec
public import Lantana.Temporal.LeadsTo

/-! # ToyMach: every byte sent is emitted

Item 5 of the toy's theorem, stated over the language, the trace definitions and the bytes
emitted since the last power event (`openBytes`), with no ghost state.  The bytes an era has
sent are those it has emitted and those in its queue.  Whenever era `g` is live and has sent
more than `n` bytes, eventually it has emitted more than `n` bytes or the power is off
(`bytesLive`).
-/

@[expose] public section

namespace Lantana.ToyMach

open scoped Lantana.TrProp

/-- Whenever era `g` is live and has sent more than `n` bytes, eventually it has emitted more
than `n` bytes or the power is off; for every `g` and `n`. -/
def bytesLive : TrProp (EventCfg Expr State Event) := fun τ =>
  ∀ g n, ((TrProp.stateEvents fun σ es _ =>
      σ.Live g ∧ n < (openBytes es).length + σ.m.queue.length)
    ⇝ₜ ((TrProp.stateEvents fun σ es _ => σ.Live g ∧ n < (openBytes es).length) ∨ₜ
      TrProp.state fun σ _ => σ.pow = false)) τ

end Lantana.ToyMach
