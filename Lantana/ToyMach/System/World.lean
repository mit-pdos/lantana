/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Ranks.Adequacy
public import Lantana.BaseLogic.Ranks.ClosedWorld
public import Lantana.ToyMach.Init
public import Lantana.ToyMach.Spec
public import Lantana.ToyMach.Ranks

/-! # ToyMach: the closed world and adequacy

The closed world `ToyGF` of the toy's cameras (`toyG`, `ToyGpreS`), a world of the tower.
`toy_adequacy` turns a start (`toyStart G`: a resource with its guarantee `G` and the power
thread's weakest precondition from it) into the trace reading of its guarantee and the fact that
no thread is ever stuck, on every fair behavior on which the declared assumptions hold;
`toy_adequacy_of_strongFair` asks for strong fairness instead. Their forms `…_at` take
`toyStartAt G`, a resource of any rank with its guarantee at an explicit rank (`P ⊨ₜ[s] G`).
See `docs/toymach.md`, §4. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open scoped Lantana.TrProp

/-! ## The closed world -/

/-- The cameras of the toy: those of the obligation model with the toy's fairness assumptions
(slots 0–11), the registry and the history of the toy (12–13) and the toy's own (19–30).  The
cameras in `Type` and `Type 1` are lifted to `Type 2`, the universe of fuel. -/
def toyG : GSig.{2} := fun
  | 0 => ⟨ULift.{2} (HeapView OblId (Agree (DiscreteO Bool)) OblMap)⟩
  | 1 => ⟨ULift.{2} (HeapView OblId (Agree (DiscreteO OblNames)) OblMap)⟩
  | 2 => ⟨Agree (DiscreteO Fuel)⟩
  | 3 => ⟨Bank Fuel⟩
  | 4 => ⟨ULift.{2} (HeapView OblId (Agree (DiscreteO GName)) OblMap)⟩
  | 5 => ⟨BCred Fuel⟩
  | 6 => ⟨ULift.{2} (HeapView Parent (Agree (DiscreteO OblIds)) ParentMap)⟩
  | 7 => ⟨ULift.{2} (HeapView ThreadId (Agree (DiscreteO ThreadStatus)) ThreadMap)⟩
  | 8 => ⟨ULift.{2} (HeapView ThreadId (Agree (DiscreteO OblIds)) ThreadMap)⟩
  | 9 => ⟨MonoList (DiscreteO MEvent)⟩
  | 10 => ⟨ULift.{2} (HeapView FairWitId (Agree (DiscreteO (Idx × Nat))) FairWitMap)⟩
  | 11 => ⟨ULift.{2} (Idx → MonoNat)⟩
  | 12 => ⟨MonoList (DiscreteO (Nat × RegEntry Ordinals.Ordinal.{1} (EventCfg Expr State Event)))⟩
  | 13 => ⟨ULift.{2} (MonoList (DiscreteO (HistEntry Expr State Event)))⟩
  | 19 => ⟨ULift.{2} (GhostVarR (Nat × Bool))⟩
  | 20 => ⟨ULift.{2} (GhostVarR (List Event))⟩
  | 21 => ⟨ULift.{2} (MonoList (DiscreteO EraNames))⟩
  | 22 => ⟨ULift.{2} (MonoList (DiscreteO Nat))⟩
  | 23 => ⟨ULift.{2} (GhostVarR (Option HartId))⟩
  | 24 => ⟨ULift.{2} (GhostVarR (List Nat))⟩
  | 25 => ⟨ULift.{2} MonoNat⟩
  | 26 => ⟨ULift.{2} (HeapView ThreadId (Agree (DiscreteO BillRecord)) ThreadMap)⟩
  | 27 => ⟨ULift.{2} (MonoList (DiscreteO (ThreadId × Nat × HartId)))⟩
  | 28 => ⟨ULift.{2} (GhostVarR (List CrashRegistry.Member))⟩
  | 29 => ⟨ULift.{2} (HeapView OblId (Agree (DiscreteO (Promise × Parent))) OblMap)⟩
  | 30 => ⟨ULift.{2} (MonoList (DiscreteO (OblId × Promise)))⟩
  | _ => ⟨ULift.{2} Unit⟩

/-- The world of the toy: the closed world of the toy's cameras. -/
abbrev ToyGF : WorldSig.{1} := WorldSig.closed toyG

instance : GhostMapG_gen ToyGF.G OblId Bool OblMap := ⟨ElemG.ofEqLift 0 rfl⟩
instance : GhostMapG_gen ToyGF.G OblId OblNames OblMap := ⟨ElemG.ofEqLift 1 rfl⟩
instance : ElemG ToyGF (Agree (DiscreteO Fuel)) := ElemG.ofEq 2 rfl
instance : ElemG ToyGF (Bank Fuel) := ElemG.ofEq 3 rfl
instance : GhostMapG_gen ToyGF.G OblId GName OblMap := ⟨ElemG.ofEqLift 4 rfl⟩
instance : ElemG ToyGF (BCred Fuel) := ElemG.ofEq 5 rfl
instance : GhostMapG_gen ToyGF.G Parent OblIds ParentMap := ⟨ElemG.ofEqLift 6 rfl⟩
instance : GhostMapG_gen ToyGF.G ThreadId ThreadStatus ThreadMap := ⟨ElemG.ofEqLift 7 rfl⟩
instance : GhostMapG_gen ToyGF.G ThreadId OblIds ThreadMap := ⟨ElemG.ofEqLift 8 rfl⟩
instance : MonoListG_gen ToyGF.G MEvent := ⟨ElemG.ofEq 9 rfl⟩
instance : GhostMapG_gen ToyGF.G FairWitId (Idx × Nat) FairWitMap := ⟨ElemG.ofEqLift 10 rfl⟩
instance : ElemG ToyGF (Idx → MonoNat) := ElemG.ofEqLift 11 rfl
instance : MonoListG_gen ToyGF.G (Nat × RegEntry ToyGF.I (EventCfg Expr State Event)) :=
  ⟨ElemG.ofEq 12 rfl⟩
instance : MonoListG_gen ToyGF.G (HistEntry Expr State Event) := ⟨ElemG.ofEqLift 13 rfl⟩

instance : OSatGpreS_gen ToyGF.G where
  boundG := inferInstance
  bankG := inferInstance

instance : OWitGpreS_gen ToyGF.G where
  credG := inferInstance

instance : OForestGpreS_gen ToyGF.G := {}

instance : OFairGpreS_gen Idx ToyGF.G where
  witG := inferInstance
  recordG := inferInstance
  countsG := inferInstance

instance : ModelGpreS_gen Idx ToyGF.G := {}

instance : RegGpreS_gen Expr State Event ToyGF.I ToyGF.G := {}

instance : TemporalGpreS_gen Idx Expr State Event ToyGF.I ToyGF.G := {}

/-- The toy's cameras (slots 19–30). -/
instance : ToyGpreS_gen ToyGF.G where
  powerG := { elemG := ElemG.ofEqLift 19 rfl }
  eventsG := { elemG := ElemG.ofEqLift 20 rfl }
  erasG := ⟨ElemG.ofEqLift 21 rfl⟩
  storesG := ⟨ElemG.ofEqLift 22 rfl⟩
  resvG := { elemG := ElemG.ofEqLift 23 rfl }
  queueG := { elemG := ElemG.ofEqLift 24 rfl }
  genG := ElemG.ofEqLift 25 rfl
  billsG := ⟨ElemG.ofEqLift 26 rfl⟩
  haltedG := ⟨ElemG.ofEqLift 27 rfl⟩
  registryG :=
    { memberG := { elemG := ElemG.ofEqLift 28 rfl }
      recordG := ⟨ElemG.ofEqLift 29 rfl⟩
      logG := ⟨ElemG.ofEqLift 30 rfl⟩ }

/-! ## The start -/

section Start

variable {GF : WorldSig} [InvGS GF] [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-- What the toy's start gives from the halves of the power mirror and of the events: a resource
that fits at a rank, with its guarantee `G`, and the power thread's weakest precondition from
it. -/
def toyStart (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(|={⊤}=>m ∃ (s : GF.I) (P : IPropAt GF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
    (P.1 -∗ |={⊤}=>m wpPower 0))

/-- `toyStart` for a resource of any rank, with its guarantee at an explicit rank. -/
def toyStartAt (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  iprop(|={⊤}=>m ∃ (s : GF.I) (P : IProp GF), (P ⊨ₜ[s] G) ∗ P ∗ (P -∗ |={⊤}=>m wpPower 0))

theorem toyStartAt_of_toyStart (G : TrProp (EventCfg Expr State Event)) :
    toyStart (GF := GF) G ⊢ toyStartAt G :=
  mupd_mono (exists_guarAt_of_exists_guar G fun P => iprop(P -∗ |={⊤}=>m wpPower 0))

end Start

/-! ## Adequacy -/

/-- `toy_adequacy` for a resource of any rank with its guarantee at an explicit rank. -/
theorem toy_adequacy_at (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [ModelGS Idx ToyGF] [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢@{IProp ToyGF} powerVar 0 false -∗ eventsVar [] -∗ toyStartAt G) :
    R τ ∧ noStuck τ := by
  refine lwp_adequacy_temporal_notStuck_gen (PROP := IProp ToyGF) (Idx := Idx)
    (φ := fun _ => True) initState initPool G R hGR τ hbeh hfair hhold hpos hinit
    (List.cons_ne_nil _ _) (.ofDec fun {_ _} => ?_)
  iintro HT Hcnt
  imod toyGS_alloc with ⟨%HG, Hp, Hp', Hg, He, He', Hn, Ha, Hh⟩
  rw [initPieces, show List.range initPool.length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨-, HB⟩
  imod stateInterp_init $$ [Hp Hg He Hn Ha Hh HB Hcnt] with Hs
  · iframe Hp Hg He Hn Ha Hh HB Hcnt
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  isplit
  · ipureintro
    trivial
  isplitl [Hs]
  · iexact Hs
  ihave Hwp := hwp $$ Hp' He'
  iunfold toyStartAt at Hwp
  imod Hwp with ⟨%s, %P, HGP, HP, Hwp⟩
  imodintro
  iexists s, P
  iframe HGP HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  rw [show initPool = [Expr.power] from rfl]
  iapply BigSepL.bigSepL_singleton.mpr
  iunfold wpPower at Hwp
  iapply lwp_mono (fun v => nomatch v) $$ Hwp

/-- Adequacy for the toy: if the initial resources give a resource that guarantees `G` and the
power thread's weakest precondition, every fair behavior from the initial configuration on which
the declared assumptions hold satisfies `G`, hence `R`, and no thread is ever stuck on it. -/
theorem toy_adequacy (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [ModelGS Idx ToyGF] [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢@{IProp ToyGF} powerVar 0 false -∗ eventsVar [] -∗ toyStart G) :
    R τ ∧ noStuck τ :=
  toy_adequacy_at G R hGR τ hbeh hfair hhold hpos hinit fun {_ _ _} => by
    iintro Hp He
    iapply toyStartAt_of_toyStart
    iapply hwp $$ Hp He

/-- `toy_adequacy_at` under strong fairness of every action of the three families. -/
theorem toy_adequacy_of_strongFair_at (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [ModelGS Idx ToyGF] [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢@{IProp ToyGF} powerVar 0 false -∗ eventsVar [] -∗ toyStartAt G) :
    R τ ∧ noStuck τ :=
  toy_adequacy_at G R hGR τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit hwp

/-- `toy_adequacy` under strong fairness of every action of the three families, in place of the
declared assumptions. -/
theorem toy_adequacy_of_strongFair (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [ModelGS Idx ToyGF] [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢@{IProp ToyGF} powerVar 0 false -∗ eventsVar [] -∗ toyStart G) :
    R τ ∧ noStuck τ :=
  toy_adequacy G R hGR τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit hwp

end Lantana.ToyMach
