/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Ranks.GuaranteeSaved

/-! Tests for saved guarantees (`Lantana/Trace/Ranks/GuaranteeSaved.lean`): the axioms of
`guar_requestMap` and `savedGuar_agree`, and a world whose ghost state at the ranks holds saved
propositions beside the registry of invariants, at which the allocation of a saved guarantee and
of a ghost map of requests are stated. -/

namespace LantanaTest.GuaranteeSaved

open Iris Iris.BI Lantana
open NoStepIndex (GProd GhostIn Component GNamed Over RegF SavedF NativeOnly nativeOnlyDec
  nativeOnlyDec_stratified nativeOnlyDec_readsNative)
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

/--
info: 'Lantana.guar_requestMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms guar_requestMap

/--
info: 'Lantana.savedGuar_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms savedGuar_agree

/-! ## A world with saved propositions -/

universe u

/-- The world of the cameras `C` at the ranks `Ordinals.Ordinal`, whose ghost state at the ranks
is the registry of invariants and saved propositions, with native labels only. -/
noncomputable def savedSig (C : GSig.{u + 1}) : WorldSig.{u} where
  G := C
  F := GProd (Over NativeOnly RegF) (GNamed (Over NativeOnly SavedF))
  U := NativeOnly

variable {C : GSig.{u + 1}}

/-- Native labels only: a raw predicate reads as its lift. -/
noncomputable def interp : (r : (savedSig C).I) →
    (savedSig C).U (Carrier (GRes (savedSig C).G) (savedSig C).F r) → IProp (savedSig C) :=
  nativeOnlyDec

instance : Stratified (interp (C := C)) := nativeOnlyDec_stratified

instance : ReadsNative (interp (C := C)) := nativeOnlyDec_readsNative

noncomputable instance : InvGS (savedSig C) := ⟨interp⟩

/-- The saved propositions are the right factor of the ghost state at the ranks. -/
noncomputable instance : GhostIn (GNamed (Over (savedSig C).U SavedF)) (savedSig C).F :=
  fun _ => @Component.right _ _ _ _ _ _ Component.refl

variable {Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx (savedSig C)]
  [TemporalGS Expr State Event (savedSig C)] [StateInterp Expr State Event (savedSig C)]
  [Fairness.Assumptions Idx Expr State]

/-- A saved guarantee is allocated at the world with saved propositions. -/
example (E : CoPset) (P : IProp (savedSig C)) {s : (savedSig C).I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) (hG : ⊢ P ⊨ₜ G) :
    ⊢ |={E}=> ∃ γ, savedGuar γ P G :=
  savedGuar_alloc E P G hG

/-- So is a ghost map of requests, as a registered invariant. -/
example [GhostMapG (savedSig C) Nat GName RequestMap] (E : CoPset)
    (N : Namespace) (s : (savedSig C).I) (G : Nat → TrProp (EventCfg Expr State Event)) :
    ⊢ |={E}=>m ∃ γm, alwaysI (Expr := Expr) (State := State) N (requestMapInv s γm G) :=
  requestMap_alloc E N s G

end LantanaTest.GuaranteeSaved
