/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources

/-! # Tests of the toy's ghost state and of the mirrors

At any base with the toy's ghost state: a ghost variable at a component splits in halves by the
proof mode's instances of fractions; events parse as eras in one way; the power-on gives an era
its names and the caller half of its mirrors, with which a store at the live era appends to both
halves of the stores; the cut turns the power off and makes the era over; the mirrors live in the
base.
See `Lantana/ToyMach/Resources.lean` and `docs/toymach.md`, §3.1. -/

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Lantana Lantana.ToyMach

/-! ## Ghost variables at a component -/

section GhostVarAt

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- The whole of a variable splits in halves, by Iris-Lean's instances of fractions. -/
example (c : Component (Option (GhostVarR Nat)) B) (a : Nat) :
    (ghostVarAt c (.own 1) a : iProp B GF) ⊢
      ghostVarAt c (.own (1 : Qp).half) a ∗ ghostVarAt c (.own (1 : Qp).half) a := by
  iintro ⟨H₁, H₂⟩
  iframe

/-- Two halves update together, and then agree. -/
example (c : Component (Option (GhostVarR Nat)) B) (a₁ a₂ b : Nat) :
    (ghostVarAt c (.own (1 : Qp).half) a₁ ∗ ghostVarAt c (.own (1 : Qp).half) a₂ : iProp B GF) ⊢
      |==> (⌜a₁ = a₂⌝ ∗ ghostVarAt c (DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half) b) := by
  iintro H
  imod ghostVarAt_update_halves_agree b $$ H with ⟨%h, H₁, H₂⟩
  imodintro
  isplitr
  · ipureintro
    exact h
  iapply ghostVarAt_op.2
  iframe H₁ H₂

end GhostVarAt

/-! ## The events so far -/

/-- An era that has emitted a byte and is over, then a new era. -/
example : Eras [.powerOn, .byteOut 1, .powerOff, .powerOn] 1 true :=
  .powerOn (es := [.powerOn, .byteOut 1, .powerOff])
    (.powerOff (es := [.powerOn, .byteOut 1])
      (.byteOut (es := [.powerOn]) 1 (.powerOn (es := []) .nil)))

/-- Well formed events parse as eras in one way: here, one era over and one open, whose bytes are
those emitted since the last power-on. -/
example {g : Nat} {p : Bool} (h : Eras [.powerOn, .byteOut 1, .powerOff, .powerOn] g p) :
    g = 1 ∧ p = true := by
  have hb : EraBytes [.powerOn, .byteOut 1, .powerOff, .powerOn] 1 (some []) :=
    .powerOn (es := [.powerOn, .byteOut 1, .powerOff])
      (.powerOff (es := [.powerOn, .byteOut 1]) (bs := [1])
        (.byteOut (es := [.powerOn]) (bs := []) 1 ⟨[2], rfl⟩ (.powerOn (es := []) .nil)))
  exact hb.eras_eq h

/-! ## The mirrors -/

section Mirrors

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ToyIn B]

/-- The power-on, then a store of `1` at the live era: the era gets its names, the caller's half
of its stores and the state's take the append, and the caller's half has a snapshot of the
stores. -/
example {σ : State} {es : List Event} :
    powerVar σ.gen false ∗ eventsVar es ∗ stateMirrors σ es ⊢@{iProp B GF}
      |==> ∃ γs, eraName σ.gen γs ∗ storesSnap γs ([0] ++ [1]) ∗ storesHalf γs ([0] ++ [1]) ∗
        stateMirrors { σ with m := ⟨[0] ++ [1], fun _ => 0, none, []⟩, pow := true }
          (es ++ [.powerOn]) := by
  iintro ⟨Hp, He, Hs⟩
  icases stateMirrors_powerOn $$ Hp Hs with ⟨%-, He', K⟩
  imod eventsVar_update _ _ (es ++ [.powerOn]) $$ He He' with ⟨-, He, He'⟩
  imod K $$ He' with ⟨%γs, #Hn, Hμ, -, -, Hs⟩
  icases stateMirrors_live (σ := { σ with m := MState.reset, pow := true }) (g := σ.gen)
    ⟨rfl, rfl⟩ $$ Hn Hs with ⟨Hμ', He', Ho', K⟩
  icases Hμ with ⟨Hl, -, -⟩
  icases Hμ' with ⟨Hl', Hr', Hq'⟩
  dsimp only [MState.reset]
  imod storesHalf_update _ _ _ [1] $$ Hl Hl' with ⟨-, Hl, Hl'⟩
  ihave #Hsn := storesHalf_snap $$ Hl
  ihave Hs := K $$ %⟨[0] ++ [1], fun _ => 0, none, []⟩ %(es ++ [.powerOn]) [Hl' Hr' Hq'] He' Ho'
  · iapply eraMirror_join $$ Hl' Hr' Hq'
  imodintro
  iexists γs
  iframe Hn Hsn Hl Hs

/-- The cut: the power goes off, the era is over, and the mirrors of the state follow, with the
events of the caller's half. -/
example {σ : State} {es : List Event} {g : Nat} :
    powerVar g true ∗ eventsVar es ∗ stateMirrors σ es ⊢@{iProp B GF}
      |==> (powerVar (g + 1) false ∗ eraOver g ∗ eventsVar (es ++ [.powerOff]) ∗
        stateMirrors { σ with gen := σ.gen + 1, pow := false } (es ++ [.powerOff])) := by
  iintro ⟨Hp, He, Hs⟩
  icases stateMirrors_cut $$ Hp Hs with ⟨%-, He', Hg, K⟩
  imod eventsVar_update _ _ (es ++ [.powerOff]) $$ He He' with ⟨-, He, He'⟩
  imod genAuth_update $$ Hg with ⟨Hg, #Ho⟩
  imod K $$ He' Hg with ⟨Hp, Hs⟩
  imodintro
  iframe Hp Ho He Hs

/-- An era that is over is below the generation of the state. -/
example {σ : State} {es : List Event} {g : Nat} :
    stateMirrors σ es ∗ eraOver g ⊢@{iProp B GF} ⌜g < σ.gen⌝ := by
  iintro ⟨Hs, #Ho⟩
  icases stateMirrors_eraOver $$ Hs Ho with ⟨%h, -⟩
  ipureintro
  exact h

/-- The mirrors live in the base. -/
example (σ : State) (es : List Event) (l : List EraNames) (γs : EraNames) (μ : MState) (g : Nat) :
    HasRank (iprop(stateMirrors σ es ∗ curMirror l σ es ∗ eraMirror γs μ ∗ eraName g γs ∗
      eraOver g ∗ storesSnap γs μ.stores) : iProp B GF) Rank.zero :=
  inferInstance

end Mirrors

end LantanaTest.ToyMach
