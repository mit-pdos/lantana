/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.GuaranteeSaved

/-! Tests for saved guarantees (`Lantana/Trace/GuaranteeSaved.lean`): the axioms of
`guar_requestMap` and `savedGuar_agree`, and a world with application labels, the saved data of
`SavedU PUnit` interpreted by `SavedU.interp`, at which the allocation of a saved guarantee and of
a ghost map of requests are stated. -/

namespace LantanaTest.GuaranteeSaved

open Iris Iris.BI Lantana
open NoStepIndex (IName SavedU SavedLabel SavedDec GhostMapG)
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

/-! ## A world with saved labels -/

universe u

/-- The world of the cameras `C` at the ranks `ULift Nat`, whose application labels are saved
data. -/
noncomputable def savedSig (C : GSig.{u}) : WorldSig.{u} where
  I := ULift.{u} Nat
  G := C
  U := SavedU PUnit.{u + 1}

variable {C : GSig.{u}}

/-- Every label decodes to `emp`. -/
noncomputable instance : InvGS (savedSig C) :=
  @InvGS.mk _ SavedU.interp SavedU.stratified_interp

instance : SavedLabel (savedSig C).U := SavedU.instSavedLabel

instance : SavedDec (InvGS.interp (GF := savedSig C)) := SavedU.savedDec_interp

noncomputable local instance : InvDomain (savedSig C) := InvDomain.full

variable {Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx (savedSig C)]
  [TemporalGS Expr State Event (savedSig C)] [StateInterp Expr State Event (savedSig C)]
  [StateInterpRank Expr State Event (savedSig C)] [Fairness.Assumptions Idx Expr State]

/-- A saved guarantee is allocated at the world with saved labels. -/
example (E : CoPset) (P : IProp (savedSig C)) {s : (savedSig C).I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ |={E}=> ∃ k, savedGuar k P G :=
  savedGuar_alloc E P G

/-- So is a ghost map of requests, as a registered invariant. -/
example [GhostMapG (savedSig C).G Nat (IName (savedSig C).I) RequestMap] (E : CoPset)
    (N : Namespace) (s : (savedSig C).I) (G : Nat → TrProp (EventCfg Expr State Event)) :
    ⊢ |={E}=>m ∃ γm, alwaysI (Expr := Expr) (State := State) N (requestMapInv s γm G) :=
  requestMap_alloc E N s G

end LantanaTest.GuaranteeSaved
