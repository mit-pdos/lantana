/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Ranks.World
public import Lantana.Trace.Ranks.GuaranteeRules
public import Lantana.ToyMach.Ranks.AtWorld

/-! Tests for the toy's trace properties and closed world: the parsing of concrete events into
eras, the instances of the world, the form of `toy_adequacy` at the trivial specification, and
the axioms of the allocation, the start and adequacy. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach

open Iris Iris.BI Iris.ProofMode
open Lantana Lantana.ToyMach
open NoStepIndex (HasRank)
open scoped Lantana.TrProp

/-! ## The events so far -/

/-- An era that has emitted `1` and `2`, closed, then an open era that has emitted `1`. -/
example : EraBytes [.powerOn, .byteOut 1, .byteOut 2, .powerOff, .powerOn, .byteOut 1] 1
    (some [1]) :=
  have h₁ : EraBytes [.powerOn, .byteOut 1, .byteOut 2, .powerOff] 1 none :=
    .powerOff (es := [.powerOn, .byteOut 1, .byteOut 2])
      (.byteOut (es := [.powerOn, .byteOut 1]) (bs := [1]) 2 (List.prefix_refl _)
        (.byteOut (es := [.powerOn]) (bs := []) 1 ⟨[2], rfl⟩ (.powerOn (es := []) .nil)))
  .byteOut (es := [.powerOn, .byteOut 1, .byteOut 2, .powerOff, .powerOn]) (bs := []) 1 ⟨[2], rfl⟩
    (.powerOn h₁)

/-- The same events, as a concatenation of eras. -/
example : EventsWellFormed [.powerOn, .byteOut 1, .byteOut 2, .powerOff, .powerOn, .byteOut 1] :=
  eventsWellFormed_iff.mpr ⟨[[1, 2]], by simp, .inr ⟨[1], ⟨[2], rfl⟩, rfl⟩⟩

/-- A byte out of order is not well formed. -/
example : ¬ EventsWellFormed [.powerOn, .byteOut 2] := by
  rintro ⟨g, o, h⟩
  obtain ⟨eras, -, -, he⟩ := eraBytes_iff.mp h
  cases o with
  | none =>
    rcases eras with _ | ⟨bs, eras⟩
    · cases he
    · rcases bs with _ | ⟨b, bs⟩ <;>
        simp [closedEras, closedEra, openEra] at he
  | some bs =>
    obtain ⟨hbs, he⟩ := he
    rcases eras with _ | ⟨bs', eras⟩
    · simp only [closedEras, List.map_nil, List.flatten_nil, List.nil_append, openEra,
        List.cons.injEq, true_and] at he
      obtain ⟨b, rest, rfl⟩ : ∃ b rest, bs = b :: rest := by
        rcases bs with _ | ⟨b, rest⟩
        · cases he
        · exact ⟨b, rest, rfl⟩
      simp only [List.map_cons, List.cons.injEq, Event.byteOut.injEq] at he
      obtain ⟨rfl, -⟩ := he
      obtain ⟨t, ht⟩ := hbs
      cases ht
    · rcases bs' with _ | ⟨b, bs'⟩ <;>
        simp [closedEras, closedEra, openEra] at he

/-- The events determine the number of closed eras and the bytes of the open one. -/
example {es : List Event} {g g' : Nat} {o o' : Option (List Nat)} (h : EraBytes es g o)
    (h' : EraBytes es g' o') : g = g' ∧ o = o' :=
  h.unique h'

/-! ## The world -/

example : TemporalGpreS Idx Expr State Event ToyGF := inferInstance

example : ToyGpreS ToyGF := inferInstance

example : StateOk initState [] initPool := StateOk.init

/-! ## Adequacy at the trivial specification -/

/-- With the trivial specification, `toy_adequacy` asks for the power thread's weakest
precondition only, and gives that no thread is ever stuck. -/
example (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [ModelGS Idx ToyGF] [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
        ⊢@{IProp ToyGF} powerVar 0 false -∗ eventsVar [] -∗ |={⊤}=>m wpPower 0) :
    noStuck τ := by
  refine (toy_adequacy ⌜True⌝ₜ (fun _ => True) (fun _ _ => trivial) τ hbeh hfair hhold hpos
    hinit fun {_ _ _} => ?_).2
  iintro Hp He
  imod hwp $$ Hp He with Hwp
  imodintro
  iexists _, ⟨iprop(True), HasRank.fits⟩
  isplitr [Hwp]
  · iapply guar_true
  isplitr [Hwp]
  · itrivial
  iintro -
  imodintro
  iexact Hwp

/-! ## Axioms -/

/--
info: 'Lantana.ToyMach.toyGS_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toyGS_alloc

/--
info: 'Lantana.ToyMach.stateInterp_init' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stateInterp_init

/--
info: 'Lantana.ToyMach.toy_adequacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_adequacy

/--
info: 'Lantana.ToyMach.toy_adequacy_of_strongFair' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_adequacy_of_strongFair

/--
info: 'Lantana.ToyMach.eraBytes_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eraBytes_iff

end LantanaTest.ToyMach
