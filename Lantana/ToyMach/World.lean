/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Adequacy.Safety
public import Lantana.ToyMach.BaseLemmas
public import Lantana.ToyMach.Spec
public import Lantana.ToyMach.SpecNoStuck

/-! # ToyMach: the closed world and adequacy

The world `ToyGF`: the ghost state of the temporal layer before allocation (slots 0–18, as in
the world of `LantanaTest.Events`, with the records of the fairness witnesses and the counts of
the toy's assumptions `Idx` in slots 17–18) and the toy's cameras (`ToyGpreS`, slots 19–30, the
last three those of the eras' crash registries).

The toy's global ghost state is allocated from nothing (`toyGS_alloc`); with the bill of the
power thread and the counts of all assumptions it makes the state interpretation at the initial
configuration (`stateInterp_init`, from the pure facts `StateOk.init`).  `toy_adequacy` packages
both over `lwp_adequacy_temporal_notStuck_si_late`: a proof of the power thread's weakest
precondition from the power thread's half of the power mirror and of the events gives, on every
fair behavior from the initial configuration on which the declared assumptions hold, the trace
reading of its guarantee and that no thread is ever stuck; `toy_adequacy_of_strongFair` asks for
the strong fairness of the three families instead of the assumptions.  The events of
`EraBytes` parse as the eras of the state interpretation (`eras_of_eraBytes`).
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals Ordinal Lantana.Model
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open scoped Lantana.TrProp Lantana.TrSpec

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

/-- The functor of saved trace predicates of the toy. -/
abbrev TrPredF : COFE.OFunctorPre :=
  DiscreteFunOF fun _ : Trace (EventCfg Expr State Event) => LaterOF IdOF

/-- The contractivity of a ghost variable's functor, as `GhostVarG` expects it (here, instance
search would find Lantana's `constOFP_rFunctorContractive` instead). -/
abbrev ghostVarFContractive (A : Type) : RFunctorContractive (GhostVarF A) :=
  @instRFunctorContractiveProdOF _ _ OFunctor.constOF_RFunctorContractive
    instRFunctorContractiveAgreeRFOfOFunctorContractive

/-- The world of the toy: the temporal layer for its assumptions and the toy's cameras. -/
def ToyGF : BundledGFunctors.{0} := fun n =>
  match n with
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨ULiftOF (constOF CoPsetDisjL)⟩
  | 2 => ⟨ULiftOF (constOF (DisjointLeibnizSet PosSet))⟩
  | 3 => ⟨ULiftOF.{4} (CreditF Ordinal.{1})⟩
  | 4 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO Bool)) OblMap))⟩
  | 5 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO OblNames)) OblMap))⟩
  | 6 => ⟨ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel)))⟩
  | 7 => ⟨ULiftOF.{4} (constOFP (Bank Fuel))⟩
  | 8 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO GName)) OblMap))⟩
  | 9 => ⟨ULiftOF.{4} (constOFP (BCred Fuel))⟩
  | 10 => ⟨ULiftOF (constOF (HeapView Parent (Agree (DiscreteO OblIds)) ParentMap))⟩
  | 11 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO ThreadStatus)) ThreadMap))⟩
  | 12 => ⟨ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent)))⟩
  | 13 => ⟨ULiftOF (constOF (MonoList (DiscreteO (Nat × RegEntry))))⟩
  | 14 => ⟨DFracAgree.DFracAgreeRF TrPredF⟩
  | 15 => ⟨ULiftOF (constOF (MonoList (DiscreteO (HistEntry Expr State Event))))⟩
  | 16 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO OblIds)) ThreadMap))⟩
  | 17 => ⟨ULiftOF (constOF (HeapView FairWitId (Agree (DiscreteO (Idx × Nat))) FairWitMap))⟩
  | 18 => ⟨ULiftOF (constOF (Idx → MonoNat))⟩
  | 19 => { F := ULiftOF (GhostVarF (Nat × Bool))
            contractive := @ULiftOF.instRFunctorContractive _ (ghostVarFContractive _) }
  | 20 => { F := ULiftOF (GhostVarF (List Event))
            contractive := @ULiftOF.instRFunctorContractive _ (ghostVarFContractive _) }
  | 21 => ⟨ULiftOF (constOF (MonoList (DiscreteO EraNames)))⟩
  | 22 => ⟨ULiftOF (constOF (MonoList (DiscreteO Nat)))⟩
  | 23 => { F := ULiftOF (GhostVarF (Option HartId))
            contractive := @ULiftOF.instRFunctorContractive _ (ghostVarFContractive _) }
  | 24 => { F := ULiftOF (GhostVarF (List Nat))
            contractive := @ULiftOF.instRFunctorContractive _ (ghostVarFContractive _) }
  | 25 => ⟨ULiftOF MonoNatRF⟩
  | 26 => ⟨ULiftOF (constOF (HeapView ThreadId (Agree (DiscreteO BillRecord)) ThreadMap))⟩
  | 27 => ⟨ULiftOF (constOF (MonoList (DiscreteO (ThreadId × Nat × HartId))))⟩
  | 28 => { F := ULiftOF (GhostVarF (List CrashRegistry.Member))
            contractive := @ULiftOF.instRFunctorContractive _ (ghostVarFContractive _) }
  | 29 => ⟨ULiftOF (constOF (HeapView OblId (Agree (DiscreteO (Promise × Parent))) OblMap))⟩
  | 30 => ⟨ULiftOF (constOF (MonoList (DiscreteO (OblId × Promise))))⟩
  | _ => ⟨constOFU Unit⟩

instance : WsatGpreS ToyGF where
  inv := ElemG.ofEq 0 (by unfold ToyGF; rfl)
  enabled := ElemG.ofEqLift 1 (by unfold ToyGF; rfl)
  disabled := ElemG.ofEqLift 2 (by unfold ToyGF; rfl)

instance : TlcGpreS ToyGF where
  elem := (ElemG.ofEq 3 (by unfold ToyGF; rfl)).ofLift

instance : InvGpreS ToyGF where
  toWsatGpreS := inferInstance
  toTlcGpreS := inferInstance

instance : OSatGpreS ToyGF where
  stateG := ⟨ElemG.ofEqLift 4 (by unfold ToyGF; rfl)⟩
  namesG := ⟨ElemG.ofEqLift 5 (by unfold ToyGF; rfl)⟩
  boundG := (ElemG.ofEq 6 (by unfold ToyGF; rfl) :
    ElemG ToyGF (ULiftOF.{4} (constOFP (Agree (DiscreteO Fuel))))).ofLift
  bankG := (ElemG.ofEq 7 (by unfold ToyGF; rfl) :
    ElemG ToyGF (ULiftOF.{4} (constOFP (Bank Fuel)))).ofLift

instance : OWitGpreS ToyGF where
  namesG := ⟨ElemG.ofEqLift 8 (by unfold ToyGF; rfl)⟩
  credG := (ElemG.ofEq 9 (by unfold ToyGF; rfl) :
    ElemG ToyGF (ULiftOF.{4} (constOFP (BCred Fuel)))).ofLift

instance : OForestGpreS ToyGF where
  kidsG := ⟨ElemG.ofEqLift 10 (by unfold ToyGF; rfl)⟩
  statusG := ⟨ElemG.ofEqLift 11 (by unfold ToyGF; rfl)⟩
  billG := ⟨ElemG.ofEqLift 16 (by unfold ToyGF; rfl)⟩

instance : MHistGpreS ToyGF where
  elem := (ElemG.ofEq 12 (by unfold ToyGF; rfl) :
    ElemG ToyGF (ULiftOF.{4} (constOFP (MonoList (DiscreteO MEvent))))).ofLift

instance : OFairGpreS Idx ToyGF where
  witG := inferInstance
  recordG := ⟨ElemG.ofEqLift 17 (by unfold ToyGF; rfl)⟩
  countsG := ElemG.ofEqLift 18 (by unfold ToyGF; rfl)

instance : ModelGpreS Idx ToyGF where

instance : RegGpreS Expr State Event ToyGF where
  listG := ⟨ElemG.ofEqLift 13 (by unfold ToyGF; rfl)⟩
  predG := { elemG := ElemG.ofEq 14 (by unfold ToyGF; rfl) }

instance : MonoListG ToyGF (HistEntry Expr State Event) :=
  ⟨ElemG.ofEqLift 15 (by unfold ToyGF; rfl)⟩

instance : TemporalGpreS Idx Expr State Event ToyGF where

/-- The toy's cameras (slots 19–30). -/
instance : ToyGpreS ToyGF where
  powerG := { elemG := @ElemG.ofEqLift _ (GhostVarF (Nat × Bool)) (ghostVarFContractive _) _ 19
                    (by unfold ToyGF; rfl) }
  eventsG := { elemG := @ElemG.ofEqLift _ (GhostVarF (List Event)) (ghostVarFContractive _) _ 20
                     (by unfold ToyGF; rfl) }
  erasG := ⟨ElemG.ofEqLift 21 (by unfold ToyGF; rfl)⟩
  storesG := ⟨ElemG.ofEqLift 22 (by unfold ToyGF; rfl)⟩
  resvG := { elemG := @ElemG.ofEqLift _ (GhostVarF (Option HartId)) (ghostVarFContractive _) _ 23
                   (by unfold ToyGF; rfl) }
  queueG := { elemG := @ElemG.ofEqLift _ (GhostVarF (List Nat)) (ghostVarFContractive _) _ 24
                    (by unfold ToyGF; rfl) }
  genG := ElemG.ofEqLift 25 (by unfold ToyGF; rfl)
  billsG := ⟨ElemG.ofEqLift 26 (by unfold ToyGF; rfl)⟩
  haltedG := ⟨ElemG.ofEqLift 27 (by unfold ToyGF; rfl)⟩
  registryG :=
    { memberG := { elemG := @ElemG.ofEqLift _ (GhostVarF (List CrashRegistry.Member))
                     (ghostVarFContractive _) _ 28 (by unfold ToyGF; rfl) }
      recordG := ⟨ElemG.ofEqLift 29 (by unfold ToyGF; rfl)⟩
      logG := ⟨ElemG.ofEqLift 30 (by unfold ToyGF; rfl)⟩ }

/-! ## Allocating the toy's ghost state -/

section Alloc

variable {GF : BundledGFunctors} [ToyGpreS GF]

/-- The toy's ghost state from its global names. -/
abbrev ToyGS.ofNames (γp γg γe γn γb γh : GName) : ToyGS GF where
  toToyGpreS := inferInstance
  powerName := γp
  genName := γg
  eventsName := γe
  erasName := γn
  billsName := γb
  haltedName := γh

omit [ToyGpreS GF] in
/-- A new ghost variable, in halves. -/
private theorem ghostVar_alloc_halves {A : Type} [GhostVarG GF A] (a : A) :
    ⊢@{IProp GF} |==> ∃ γ, (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) := by
  imod ghost_var_alloc a with ⟨%γ, H⟩
  imodintro
  iexists γ
  have h := ghost_var_split (GF := GF) γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  iapply h $$ H

/-- The toy's global ghost state, from nothing: both halves of the power mirror at generation `0`
with the power off, the generation at `0`, both halves of the events at `[]`, no era names, no
records of bills and no records of halted harts. -/
theorem toyGS_alloc :
    ⊢@{IProp GF} |==> ∃ _ : ToyGS GF, powerVar 0 false ∗ powerVar 0 false ∗ genAuth 0 ∗
      eventsVar [] ∗ eventsVar [] ∗ erasAuth [] ∗ billsAuth ∅ ∗ haltedAuth [] := by
  imod ghostVar_alloc_halves (GF := GF) ((0, false) : Nat × Bool) with ⟨%γp, Hp, Hp'⟩
  imod ghostVar_alloc_halves (GF := GF) ([] : List Event) with ⟨%γe, He, He'⟩
  imod MonoList.own_alloc (GF := GF) ([] : List EraNames) with ⟨%γn, Hn, -⟩
  imod @MonoNat.own_alloc GF ⟨ToyGpreS.genG, 0⟩ ⟨0⟩ with ⟨%γg, Hg, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := ThreadId) (V := BillRecord) (H := ThreadMap)
    with ⟨%γb, Hb⟩
  imod MonoList.own_alloc (GF := GF) ([] : List (ThreadId × Nat × HartId)) with ⟨%γh, Hh, -⟩
  imodintro
  letI : ToyGS GF := ToyGS.ofNames γp γg γe γn γb γh
  iexists inferInstance
  have hg : @MonoNat.auth_own GF ⟨ToyGpreS.genG, 0⟩ γg (.own 1) ⟨0⟩ = genAuth (GF := GF) 0 := rfl
  rw [← hg]
  unfold powerVar eventsVar erasAuth billsAuth haltedAuth
  iframe Hp Hp' Hg He He' Hn Hb Hh

end Alloc

/-! ## The start -/

section Start

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-- The pure facts of the state interpretation hold at the initial configuration. -/
theorem StateOk.init : StateOk initState [] initPool :=
  ⟨Shape.init MState.reset, MState.viewOk_reset, .nil⟩

open Iris.Std in
/-- The state interpretation at the initial configuration, from the power mirror's half, the
generation, the events' half, no era names, no records of bills and no records of halted harts,
with the power thread's empty bill and the counts of all assumptions; the ledger makes the power
thread's record and keeps both its halves, keeps the counts of the threads not yet forked, and
drops those of the power thread, which never grants an assumption. -/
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

/-- **Adequacy for the toy.** If, for every allocation of the temporal and the toy's ghost state,
the ordinal credits `£ₒ c` and the halves of the power mirror and of the events that the state
interpretation does not hold give a resource `P` that guarantees `G` and the power thread's
weakest precondition, then every behavior from the initial configuration on which the threads
are fairly scheduled and the declared assumptions hold satisfies `G.external`, hence `R`, and no
thread is ever stuck on it. -/
theorem toy_adequacy (c : Fuel) (G : TrSpec Expr State Event ToyGF)
    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hhold : Fairness.Assumptions.hold (Idx := Idx) (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [ModelGS Idx ToyGF] [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢ £ₒ c -∗ powerVar 0 false -∗ eventsVar [] -∗
        |={⊤}=>m ∃ P : IProp ToyGF, (P ⊨ₜ G) ∗ P ∗ (P -∗ |={⊤}=>m wpPower 0)) :
    R τ ∧ noStuck τ := by
  refine lwp_adequacy_temporal_notStuck_si_late (Ectx := Unit) (GF := ToyGF) (Idx := Idx)
    initState initPool G R hGR τ hbeh hfair hhold hpos hinit (List.cons_ne_nil _ _)
    fun {_ _} => ⟨c, ?_⟩
  iintro Hc HT Hcnt
  imod toyGS_alloc (GF := ToyGF) with ⟨%HG, Hp, Hp', Hg, He, He', Hn, Ha, Hh⟩
  rw [show List.range initPool.length = [0] from rfl]
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨-, HB⟩
  imod stateInterp_init $$ [Hp Hg He Hn Ha Hh HB Hcnt] with Hs
  · iframe Hp Hg He Hn Ha Hh HB Hcnt
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  isplitl [Hs]
  · iexact Hs
  imod hwp $$ Hc Hp' He' with ⟨%P, HGP, HP, Hwp⟩
  imodintro
  iexists P
  iframe HGP HP
  iintro HP
  imod Hwp $$ HP with Hwp
  imodintro
  rw [show initPool = [Expr.power] from rfl]
  iapply BigSepL.bigSepL_singleton.mpr
  iunfold wpPower at Hwp
  iapply lwp_mono (fun v => nomatch v) $$ Hwp

/-- **Adequacy for the toy, under strong fairness.** The premise of `toy_adequacy` gives the trace
reading of `G` and that no thread is ever stuck on every fairly scheduled behavior from the
initial configuration on which every action of the three families is strongly fair. -/
theorem toy_adequacy_of_strongFair (c : Fuel) (G : TrSpec Expr State Event ToyGF)
    (R : TrProp (EventCfg Expr State Event)) (hGR : G.external ⊆ R)
    (τ : Trace (EventCfg Expr State Event)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hv : ∀ i t, (Idx.action (.visible i t)).strongFair (τ.map EventCfg.cfg))
    (hp : ∀ i, (Idx.action (.progress i)).strongFair (τ.map EventCfg.cfg))
    (ha : ∀ i, (Idx.action (.arm i)).strongFair (τ.map EventCfg.cfg)) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (initPool, initState))
    (hwp : ∀ [ModelGS Idx ToyGF] [TemporalGS Expr State Event ToyGF] [ToyGS ToyGF],
      ⊢ £ₒ c -∗ powerVar 0 false -∗ eventsVar [] -∗
        |={⊤}=>m ∃ P : IProp ToyGF, (P ⊨ₜ G) ∗ P ∗ (P -∗ |={⊤}=>m wpPower 0)) :
    R τ ∧ noStuck τ :=
  toy_adequacy c G R hGR τ hbeh hfair (hold_of_strongFair hv hp ha) hpos hinit hwp

end Lantana.ToyMach
