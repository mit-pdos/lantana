/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.Safety
public import Lantana.BaseLogic.ClosedWorld
public import Lantana.ToyMach.BaseLemmas
public import Lantana.ToyMach.Spec
public import Lantana.ToyMach.SpecNoStuck

/-! # ToyMach: the closed world and adequacy

The closed world `ToyGF` of the toy's cameras (`toyG`, `ToyGpreS`), the allocation of the toy's
ghost state (`toyGS_alloc`) and the state interpretation at the initial configuration
(`stateInterp_init`).  `toy_adequacy` turns a proof of the power thread's weakest precondition
into the trace reading of its guarantee and the fact that no thread is ever stuck, on every fair
behavior on which the declared assumptions hold; `toy_adequacy_of_strongFair` asks for strong
fairness instead. Their forms `…_at` take a resource of any rank with its guarantee at an explicit
rank (`P ⊨ₜ[s] G`).
See `docs/toymach.md`, §4. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open scoped Lantana.TrProp

/-! ## The events -/

/-- Well-formed events parse as eras, the last one open exactly when the bytes of an open era are
given. -/
theorem eras_of_eraBytes {es : List Event} {g : Nat} {o : Option (List Nat)}
    (h : EraBytes es g o) : Eras es g o.isSome := by
  induction h with
  | nil => exact .nil
  | powerOn _ ih => exact .powerOn ih
  | byteOut b _ _ ih => exact .byteOut b ih
  | powerOff _ ih => exact .powerOff ih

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
abbrev ToyGF : WorldSig.{2} := WorldSig.closed toyG

instance : GhostMapG ToyGF.G OblId Bool OblMap := ⟨ElemG.ofEqLift 0 rfl⟩
instance : GhostMapG ToyGF.G OblId OblNames OblMap := ⟨ElemG.ofEqLift 1 rfl⟩
instance : ElemG ToyGF (Agree (DiscreteO Fuel)) := ElemG.ofEq 2 rfl
instance : ElemG ToyGF (Bank Fuel) := ElemG.ofEq 3 rfl
instance : GhostMapG ToyGF.G OblId GName OblMap := ⟨ElemG.ofEqLift 4 rfl⟩
instance : ElemG ToyGF (BCred Fuel) := ElemG.ofEq 5 rfl
instance : GhostMapG ToyGF.G Parent OblIds ParentMap := ⟨ElemG.ofEqLift 6 rfl⟩
instance : GhostMapG ToyGF.G ThreadId ThreadStatus ThreadMap := ⟨ElemG.ofEqLift 7 rfl⟩
instance : GhostMapG ToyGF.G ThreadId OblIds ThreadMap := ⟨ElemG.ofEqLift 8 rfl⟩
instance : MonoListPG ToyGF MEvent := ⟨ElemG.ofEq 9 rfl⟩
instance : GhostMapG ToyGF.G FairWitId (Idx × Nat) FairWitMap := ⟨ElemG.ofEqLift 10 rfl⟩
instance : ElemG ToyGF (Idx → MonoNat) := ElemG.ofEqLift 11 rfl
instance : MonoListG ToyGF.G (Nat × RegEntry ToyGF.I (EventCfg Expr State Event)) :=
  ⟨ElemG.ofEq 12 rfl⟩
instance : MonoListG ToyGF.G (HistEntry Expr State Event) := ⟨ElemG.ofEqLift 13 rfl⟩

instance : OSatGpreS ToyGF where
  boundG := inferInstance
  bankG := inferInstance

instance : OWitGpreS ToyGF where
  credG := inferInstance

instance : OForestGpreS ToyGF := {}

instance : OFairGpreS Idx ToyGF where
  witG := inferInstance
  recordG := inferInstance
  countsG := inferInstance

instance : ModelGpreS Idx ToyGF := {}

instance : RegGpreS Expr State Event ToyGF := {}

instance : TemporalGpreS Idx Expr State Event ToyGF := {}

/-- The toy's cameras (slots 19–30). -/
instance : ToyGpreS ToyGF where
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

/-! ## Allocating the toy's ghost state -/

section Alloc

variable {GF : WorldSig} [ToyGpreS GF]

/-- The toy's ghost state from its global names. -/
abbrev ToyGS.ofNames (γp γg γe γn γb γh : GName) : ToyGS GF where
  toToyGpreS := inferInstance
  powerName := γp
  genName := γg
  eventsName := γe
  erasName := γn
  billsName := γb
  haltedName := γh

/-- The toy's global ghost state, from nothing: both halves of the power mirror at generation `0`
with the power off, the generation at `0`, both halves of the events at `[]`, no era names, no
records of bills and no records of halted harts. -/
theorem toyGS_alloc :
    ⊢@{IProp GF} |==> ∃ _ : ToyGS GF, powerVar 0 false ∗ powerVar 0 false ∗ genAuth 0 ∗
      eventsVar [] ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth [] := by
  letI : MonoNatG GF.G := ⟨ToyGpreS.genG, 0⟩
  imod ghostVar_halves_alloc (GF := GF) ((0, false) : Nat × Bool) with ⟨%γp, Hp, Hp'⟩
  imod ghostVar_halves_alloc (GF := GF) ([] : List Event) with ⟨%γe, He, He'⟩
  imod MonoList.own_alloc (G := GF.G) ([] : List EraNames) with ⟨%γn, Hn, -⟩
  imod MonoNat.own_alloc (G := GF.G) ⟨0⟩ with ⟨%γg, Hg, -⟩
  imod ghost_map_alloc_empty (G := GF.G) (K := ThreadId) (V := BillRecord) (H := ThreadMap)
    with ⟨%γb, Hb⟩
  imod MonoList.own_alloc (G := GF.G) ([] : List (ThreadId × Nat × HartId)) with ⟨%γh, Hh, -⟩
  imodintro
  letI : ToyGS GF := ToyGS.ofNames γp γg γe γn γb γh
  iexists inferInstance
  have hg : MonoNat.auth_own (G := GF.G) (I := GF.I) (U := GF.U) γg (.own 1) ⟨0⟩ =
    genAuth (GF := GF) 0 := rfl
  rw [← hg]
  unfold powerVar eventsVar erasAuth billsAuth haltedAuth
  iframe Hp Hp' Hg He He' Hn Hb Hh

end Alloc

/-! ## The start -/

section Start

variable {GF : WorldSig} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-- The pure facts of the state interpretation hold at the initial configuration. -/
theorem StateOk.init : StateOk initState [] initPool :=
  ⟨Shape.init MState.reset, MState.viewOk_reset, .nil⟩

open Iris.Std in
/-- The state interpretation at the initial configuration, from the halves of the mirrors that
it holds, no era names, no records, the power thread's empty bill and the counts of all
assumptions. -/
theorem stateInterp_init :
    powerVar 0 false ∗ genAuth 0 ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth [] ∗
      thCarriers 0 ∅ ∗ Fair.counts (fun _ : Idx => some 0) ⊢@{IProp GF}
      |==> stateInterp initState [] initPool := by
  rw [stateInterp_eq]
  iintro ⟨Hp, Hg, He, Hn, Ha, Hh, HB, Hc⟩
  imod billIs_alloc ∅ 0 ∅ (get?_empty 0) $$ Ha with ⟨Ha, Hb, Hb'⟩
  imodintro
  isplitr
  · ipureintro
    exact StateOk.init
  isplitl [Hp Hg He Hn]
  · unfold stateMirrors initState
    iframe Hp Hg He
    iexists []
    iframe Hn
    isplitr
    · ipureintro
      rfl
    · rw [curMirror_of_pow_eq_false rfl]
      iempintro
  isplitr [Hh]
  · unfold ledger
    rw [show initPool = [Expr.power] from rfl, List.length_singleton]
    icases (Fair.countsOn_true (GF := GF) (fun _ : Idx => 0)).2 $$ Hc with Hc
    icases (Fair.countsOn_union (GF := GF) (S := fun _ => True) (S₁ := fun f : Idx => f.owner = 0)
      (S₂ := fun f : Idx => 1 ≤ f.owner) (fun _ => 0)
      (fun f => show True ↔ f.owner = 0 ∨ 1 ≤ f.owner from
        ⟨fun _ => Nat.eq_zero_or_pos _, fun _ => trivial⟩)
      (fun f (h₁ : f.owner = 0) (h₂ : 1 ≤ f.owner) => by
        rw [h₁] at h₂
        exact Nat.not_succ_le_zero 0 h₂)).1 $$ Hc with ⟨-, Hc⟩
    iframe Hc
    isplitl [Ha]
    · iexists _
      iframe Ha
      ipureintro
      intro j hj
      rw [get?_insert_ne (show 0 ≠ j by omega), get?_empty]
    iapply BigSepL.bigSepL_singleton.mpr
    iexists ∅
    rw [ledgerEntry_power]
    iframe Hb HB Hb'
  · unfold haltedMirror
    iexists []
    iframe Hh
    ipureintro
    exact nofun

end Start

/-! ## Adequacy -/

/-- **Adequacy for the toy.**  If the initial resources give a resource `P` of any rank that
guarantees `G` at some rank and the power thread's weakest precondition, then every fair behavior
from the initial configuration on which the declared assumptions hold satisfies `G`, hence `R`,
and no thread is ever stuck on it. -/
theorem toy_adequacy_at (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [InvDomain ToyGF] [FullDomain ToyGF] [ModelGS Idx ToyGF]
        [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢ powerVar 0 false -∗ eventsVar [] -∗
        |={⊤}=>m ∃ (s : ToyGF.I) (P : IProp ToyGF), (P ⊨ₜ[s] G) ∗ P ∗
          (P -∗ |={⊤}=>m wpPower 0)) :
    R τ ∧ noStuck τ := by
  refine lwp_adequacy_temporal_notStuck_si_late_at (Ectx := Unit) (GF := ToyGF) (Idx := Idx)
    initState initPool G R hGR τ hbeh hfair hhold hpos hinit (List.cons_ne_nil _ _)
    fun {_ _ _ _} => ?_
  iintro HT Hcnt
  imod toyGS_alloc (GF := ToyGF) with ⟨%HG, Hp, Hp', Hg, He, He', Hn, Ha, Hh⟩
  rw [show List.range initPool.length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨-, HB⟩
  imod stateInterp_init $$ [Hp Hg He Hn Ha Hh HB Hcnt] with Hs
  · iframe Hp Hg He Hn Ha Hh HB Hcnt
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  isplitl [Hs]
  · iexact Hs
  imod hwp $$ Hp' He' with ⟨%s, %P, HGP, HP, Hwp⟩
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

/-- **Adequacy for the toy.**  If the initial resources give a resource `P` that guarantees `G`
and the power thread's weakest precondition, then every fair behavior from the initial
configuration on which the declared assumptions hold satisfies `G`, hence `R`, and no thread is
ever stuck on it. -/
theorem toy_adequacy (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [InvDomain ToyGF] [FullDomain ToyGF] [ModelGS Idx ToyGF]
        [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢ powerVar 0 false -∗ eventsVar [] -∗
        |={⊤}=>m ∃ (s : ToyGF.I) (P : IPropAt ToyGF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
          (P.1 -∗ |={⊤}=>m wpPower 0)) :
    R τ ∧ noStuck τ :=
  toy_adequacy_at G R hGR τ hbeh hfair hhold hpos hinit fun {_ _ _ _ _} => by
    iintro Hp He
    iapply mupd_mono (premise_of_premiseAt G fun P => iprop(P -∗ |={⊤}=>m wpPower 0))
    iapply hwp $$ Hp He

/-- **Adequacy for the toy, under strong fairness.** The premise of `toy_adequacy_at` gives the
trace reading of `G` and that no thread is ever stuck on every fairly scheduled behavior from the
initial configuration on which every action of the three families is strongly fair. -/
theorem toy_adequacy_of_strongFair_at (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [InvDomain ToyGF] [FullDomain ToyGF] [ModelGS Idx ToyGF]
        [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢ powerVar 0 false -∗ eventsVar [] -∗
        |={⊤}=>m ∃ (s : ToyGF.I) (P : IProp ToyGF), (P ⊨ₜ[s] G) ∗ P ∗
          (P -∗ |={⊤}=>m wpPower 0)) :
    R τ ∧ noStuck τ :=
  toy_adequacy_at G R hGR τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit hwp

/-- **Adequacy for the toy, under strong fairness.** The premise of `toy_adequacy` gives the trace
reading of `G` and that no thread is ever stuck on every fairly scheduled behavior from the
initial configuration on which every action of the three families is strongly fair. -/
theorem toy_adequacy_of_strongFair (G : TrProp (EventCfg Expr State Event))
    (R : TrProp (EventCfg Expr State Event)) (hGR : G ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [InvDomain ToyGF] [FullDomain ToyGF] [ModelGS Idx ToyGF]
        [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢ powerVar 0 false -∗ eventsVar [] -∗
        |={⊤}=>m ∃ (s : ToyGF.I) (P : IPropAt ToyGF s), (P.1 ⊨ₜ G) ∗ P.1 ∗
          (P.1 -∗ |={⊤}=>m wpPower 0)) :
    R τ ∧ noStuck τ :=
  toy_adequacy G R hGR τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit hwp

end Lantana.ToyMach
